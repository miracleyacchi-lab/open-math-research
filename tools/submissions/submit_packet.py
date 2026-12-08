#!/usr/bin/env python3
"""Validate a proof packet offline; explicitly prepare or submit it using scoped Git."""
import argparse
from contextlib import contextmanager
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import quote, urlencode

SHA1 = re.compile(r'[0-9a-f]{40}\Z')
SHA256 = re.compile(r'[0-9a-f]{64}\Z')
SOURCE = re.compile(r'(proofs|reductions|statements)/[A-Za-z0-9][A-Za-z0-9_.-]*\.lean\Z')
REPOSITORY = re.compile(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+\Z')


class Stop(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise Stop(message)


def no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'Duplicate JSON key: ' + key)
        result[key] = value
    return result


def read_json(path):
    return json.loads(Path(path).read_text(encoding='utf-8'), object_pairs_hook=no_duplicate_keys)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def blob_id(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def write_json(path, value):
    temporary = path.with_suffix(path.suffix + '.tmp')
    temporary.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    temporary.chmod(0o600)
    temporary.replace(path)


@contextmanager
def exclusive_work_lock(work):
    path = work / '.lock'
    try:
        descriptor = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
    except FileExistsError as exc:
        raise Stop('Work directory is locked: ' + str(path)
                   + '. Inspect its PID and the running process before manually removing a stale lock; '
                   'the helper never removes an existing lock automatically.') from exc
    identity = os.fstat(descriptor)
    try:
        with os.fdopen(descriptor, 'w', encoding='utf-8') as handle:
            json.dump({'pid': os.getpid(), 'created_at_utc': dt.datetime.now(dt.timezone.utc).isoformat()}, handle)
            handle.write('\n')
        yield
    finally:
        # Do not remove a replacement lock if somebody manually removed ours.
        try:
            current = path.stat()
            if (current.st_dev, current.st_ino) == (identity.st_dev, identity.st_ino):
                path.unlink()
        except FileNotFoundError:
            pass


def validate_packet(directory):
    directory = directory.resolve()
    manifest_data = (directory / 'SUBMISSION_MANIFEST.json').read_bytes()
    manifest = json.loads(manifest_data, object_pairs_hook=no_duplicate_keys)
    rows = manifest['files']
    require(isinstance(rows, list) and 1 <= len(rows) <= 200, 'Expected 1..200 files')
    sources, blobs, types = {}, {}, {}
    for row in rows:
        path = row['file']
        require(isinstance(path, str) and SOURCE.fullmatch(path), 'Unsafe source path: ' + repr(path))
        require(path not in sources, 'Duplicate source path: ' + path)
        local = directory / 'files' / path
        require(all(not p.is_symlink() for p in (directory / 'files', local.parent, local)),
                'Symlinks are not accepted: ' + path)
        data = local.read_bytes()
        data.decode('utf-8')
        require(type(row['bytes']) is int and len(data) == row['bytes'] <= 524288,
                'Size differs or exceeds 512 KiB: ' + path)
        require(isinstance(row['sha256'], str) and SHA256.fullmatch(row['sha256'])
                and sha256(data) == row['sha256'], 'SHA-256 differs: ' + path)
        require(isinstance(row['git_blob'], str) and SHA1.fullmatch(row['git_blob'])
                and blob_id(data) == row['git_blob'], 'Git blob differs: ' + path)
        sources[path], blobs[path] = data, row['git_blob']
        types[path.split('/', 1)[0]] = types.get(path.split('/', 1)[0], 0) + 1
    actual = set()
    for parent, directories, files in os.walk(directory / 'files', followlinks=False):
        require(all(not (Path(parent) / name).is_symlink() for name in directories + files),
                'The files directory contains a symlink')
        actual.update((Path(parent) / name).relative_to(directory / 'files').as_posix() for name in files)
    require(actual == set(sources), 'Manifest and files directory have different file sets')
    sums = ''.join(sha256(sources[path]) + '  ' + path + '\n' for path in sorted(sources)).encode()
    require((directory / 'SHA256SUMS').read_bytes() == sums, 'SHA256SUMS is not the canonical listing')
    digest = sha256(sums)
    require(manifest['packet_source_set_sha256'] == digest, 'Packet digest differs')
    require(manifest['submission_files'] == len(sources), 'Manifest file count differs')
    require(manifest['total_source_bytes'] == sum(map(len, sources.values())), 'Manifest byte total differs')
    for kind in ('proofs', 'reductions', 'statements'):
        if kind in manifest:
            require(manifest[kind] == types.get(kind, 0), 'Manifest count differs: ' + kind)
    prerequisites = {}
    dependency_path = directory / 'DEPENDENCIES.json'
    if dependency_path.exists():
        for row in read_json(dependency_path).get('base_reduction_dependencies', []):
            path, blob = row['file'], row['git_blob']
            require(SOURCE.fullmatch(path) and SHA1.fullmatch(blob), 'Invalid prerequisite fingerprint')
            require(path not in prerequisites and path not in sources, 'Duplicate/overlapping prerequisite')
            prerequisites[path] = blob
    return {'sources': sources, 'blobs': blobs, 'digest': digest,
            'manifest_sha256': sha256(manifest_data), 'prerequisites': prerequisites,
            'summary': {'source_set_sha256': digest, 'files': len(sources),
                        'source_bytes': sum(map(len, sources.values())), 'types': types,
                        'prerequisite_fingerprints': len(prerequisites),
                        'lean_executed': False, 'official_acceptance': False}}


def clean_environment():
    env = dict(os.environ, GIT_TERMINAL_PROMPT='0', GIT_NO_LAZY_FETCH='1', GH_PROMPT_DISABLED='1')
    for name in list(env):
        if name.startswith('GIT_TRACE') or name in ('GIT_CURL_VERBOSE', 'GH_DEBUG'):
            env.pop(name)
    return env


class Commands:
    def run(self, arguments, data=None, env=None):
        try:
            return subprocess.run(arguments, input=data, capture_output=True,
                                  env=env or clean_environment(), timeout=60)
        except subprocess.TimeoutExpired as exc:
            raise Stop('Operation timed out; its remote result may be unknown. Resume the same work directory; '
                       'do not create another branch or repeat a POST manually.') from exc


def http_response(raw):
    text = raw.decode('utf-8', errors='replace').replace('\r\n', '\n')
    headers, status = {}, None
    while text.startswith('HTTP/'):
        block, separator, text = text.partition('\n\n')
        require(separator, 'Incomplete HTTP response headers')
        first, *lines = block.splitlines()
        status = int(first.split()[1])
        headers = {line.split(':', 1)[0].lower(): line.split(':', 1)[1].strip()
                   for line in lines if ':' in line}
    return status, headers, text


class API:
    def __init__(self, work, commands=None):
        self.work, self.commands = work, commands or Commands()

    def call(self, path, method='GET', payload=None, allow_missing=False):
        command = ['gh', 'api', '--include', '--method', method, path]
        if payload is not None:
            request = self.work / 'request.json'
            write_json(request, payload)
            command += ['--input', str(request)]
        result = self.commands.run(command)
        status, headers, body = http_response(result.stdout)
        if allow_missing and status == 404:
            return None
        if result.returncode or (status is not None and status >= 400):
            message = body or result.stderr.decode(errors='replace')
            rate = status == 429 or 'rate limit' in message.lower() or 'retry-after' in headers
            if rate:
                raise Stop('GitHub rate limit: stop this attempt. Retry-After=' + headers.get('retry-after', 'not supplied')
                           + '; X-RateLimit-Reset=' + headers.get('x-ratelimit-reset', 'not supplied')
                           + '. No automatic retry was made.')
            raise Stop('GitHub request failed (' + str(status) + '): ' + message[:800]
                       + ('. A failed write response does not establish that nothing changed; resume this work directory.'
                          if method != 'GET' else ''))
        return json.loads(body, object_pairs_hook=no_duplicate_keys)


class Git:
    def __init__(self, work, upstream, owner, object_cache=None, commands=None):
        self.repo, self.commands = work / 'git', commands or Commands()
        self.env = clean_environment()
        self.env.update(GIT_AUTHOR_NAME=owner, GIT_COMMITTER_NAME=owner,
                        GIT_AUTHOR_EMAIL=owner + '@users.noreply.github.com',
                        GIT_COMMITTER_EMAIL=owner + '@users.noreply.github.com')
        if not self.repo.exists():
            self.run('init', '--bare', str(self.repo), outside=True)
            if object_cache:
                cache = object_cache.resolve()
                require(cache.is_dir() and '\n' not in str(cache), 'Invalid local object-cache path')
                (self.repo / 'objects/info/alternates').write_text(str(cache) + '\n', encoding='utf-8')
            for key, value in [('core.repositoryformatversion', '1'),
                               ('remote.origin.url', 'https://github.com/' + upstream + '.git'),
                               ('remote.origin.promisor', 'true'),
                               ('remote.origin.partialclonefilter', 'blob:none')]:
                self.run('config', key, value)
        require(self.run('config', '--get', 'remote.origin.url').decode().strip()
                == 'https://github.com/' + upstream + '.git', 'Work repository belongs to another upstream')

    def run(self, *arguments, data=None, outside=False):
        command = ['git'] + ([] if outside else ['--git-dir=' + str(self.repo)]) + list(arguments)
        result = self.commands.run(command, data=data, env=self.env)
        require(result.returncode == 0, result.stderr.decode(errors='replace')[-1500:])
        return result.stdout

    def fetch_main(self):
        self.run('fetch', '--no-tags', '--depth=1', '--filter=blob:none', 'origin', 'main')
        return self.run('rev-parse', 'FETCH_HEAD').decode().strip()

    def entries(self, ref):
        entries = {}
        for row in self.run('ls-tree', '-z', ref).decode().split('\0'):
            if row:
                header, name = row.split('\t', 1)
                entries[name] = header.split()
        return entries

    def audit_base(self, base, packet):
        root = self.entries(base)
        folders = {path.split('/')[0] for path in (*packet['sources'], *packet['prerequisites'])}
        subtrees = {folder: self.entries(base + ':' + folder) if folder in root else {} for folder in folders}
        for path in packet['sources']:
            folder, filename = path.split('/', 1)
            require(filename not in subtrees[folder], 'Upstream path already exists; re-review the packet: ' + path)
        for path, blob in packet['prerequisites'].items():
            folder, filename = path.split('/', 1)
            require(subtrees[folder].get(filename) == ['100644', 'blob', blob],
                    'Upstream prerequisite changed or is absent: ' + path)
        return root, subtrees

    def make_commit(self, base, packet):
        root, subtrees = self.audit_base(base, packet)
        for path, data in packet['sources'].items():
            folder, filename = path.split('/', 1)
            blob = self.run('hash-object', '-w', '--stdin', data=data).decode().strip()
            require(blob == packet['blobs'][path], 'Internal Git blob mismatch')
            subtrees[folder][filename] = ['100644', 'blob', blob]
        def make_tree(entries):
            raw = ''.join(' '.join(value) + '\t' + name + '\0' for name, value in sorted(entries.items())).encode()
            return self.run('mktree', '-z', '--missing', data=raw).decode().strip()
        for folder in {path.split('/')[0] for path in packet['sources']}:
            root[folder] = ['040000', 'tree', make_tree(subtrees[folder])]
        tree = make_tree(root)
        message = ('Submit reviewed proof packet\n\nSource-set-SHA256: ' + packet['digest']
                   + '\nOfficial verification and acceptance pending.\n').encode()
        commit = self.run('commit-tree', tree, '-p', base, data=message).decode().strip()
        self.audit_commit(base, commit, packet)
        return {'base': base, 'tree': tree, 'commit': commit}

    def audit_commit(self, base, commit, packet):
        require(self.run('rev-parse', commit + '^').decode().strip() == base, 'Prepared commit parent differs')
        changed = self.run('diff-tree', '--no-commit-id', '--name-status', '-r', base, commit).decode().splitlines()
        require(sorted(changed) == sorted('A\t' + path for path in packet['sources']),
                'Prepared commit contains unexpected changes')
        for folder in {path.split('/')[0] for path in packet['sources']}:
            entries = self.entries(commit + ':' + folder)
            for path, blob in packet['blobs'].items():
                if path.startswith(folder + '/'):
                    require(entries.get(path.split('/', 1)[1]) == ['100644', 'blob', blob],
                            'Prepared commit source differs: ' + path)


def verify_pr(api, upstream, fork, branch, packet, number, expected_head=None):
    pr = api.call('repos/' + upstream + '/pulls/' + str(number))
    require(pr['head']['repo']['full_name'] == fork and pr['head']['ref'] == branch,
            'PR head belongs to another repository or branch')
    require(pr['base']['repo']['full_name'] == upstream and pr['base']['ref'] == 'main', 'PR base differs')
    require(expected_head is None or pr['head']['sha'] == expected_head, 'PR head changed')
    require(pr['changed_files'] == len(packet['sources']), 'PR changed-file count differs')
    files = []
    for page in range(1, (len(packet['sources']) + 99) // 100 + 1):
        files += api.call('repos/' + upstream + '/pulls/' + str(number) + '/files?per_page=100&page=' + str(page))
    require(len(files) == len(packet['sources']) and all(row['status'] == 'added' for row in files)
            and {row['filename']: row['sha'] for row in files} == packet['blobs'], 'PR file identities differ')
    live_ref = api.call('repos/' + fork + '/git/ref/heads/' + quote(branch, safe='/'))
    require(live_ref['object']['sha'] == pr['head']['sha'], 'Fork head changed during PR verification')
    status = ('existing_closed_pr_review_required' if pr['state'] != 'open'
              else 'existing_draft_pr_review_required' if pr['draft'] else 'submitted_pending_official_verdict')
    return {'status': status,
            'url': pr['html_url'], 'number': pr['number'], 'state': pr['state'], 'draft': pr['draft'],
            'head': pr['head']['sha'], 'source_set_sha256': packet['digest'],
            'verified_files': len(files), 'official_acceptance': False,
            'observed_at_utc': dt.datetime.now(dt.timezone.utc).isoformat()}


def submit(args, packet):
    require(REPOSITORY.fullmatch(args.upstream) and REPOSITORY.fullmatch(args.fork or ''), 'Use owner/repository names')
    branch = args.branch or 'submission/packet-' + packet['digest'][:16]
    require(branch not in ('main', 'master', 'trunk') and not branch.startswith('refs/'), 'Use a dedicated submission branch')
    require(Commands().run(['git', 'check-ref-format', '--branch', branch]).returncode == 0, 'Invalid Git branch')
    body = ''
    if args.submit:
        require(args.expected_digest == packet['digest'], '--submit requires the matching --expected-digest')
        require(args.title and args.body_file, '--submit requires --title and --body-file')
        require(len(packet['sources']) == 1 or args.title.startswith('[batch] '), 'Multiple files require a [batch] title')
        body = args.body_file.read_text(encoding='utf-8')
        require(bool(body.strip()) and len(args.title) <= 250, 'Provide a nonempty PR body and a title of at most 250 characters')
    work = (args.work_dir or args.packet / '.submit-work').resolve()
    require(not work.is_relative_to((args.packet / 'files').resolve()), 'Work directory cannot be inside packet/files')
    identity = {'upstream': args.upstream, 'fork': args.fork, 'branch': branch,
                'digest': packet['digest'], 'manifest_sha256': packet['manifest_sha256']}
    work.mkdir(parents=True, exist_ok=True, mode=0o700)
    with exclusive_work_lock(work):
        return submit_locked(args, packet, work, identity, branch, body)


def submit_locked(args, packet, work, identity, branch, body):
    state_path = work / 'state.json'
    if state_path.exists():
        state = read_json(state_path)
        require(state['identity'] == identity, 'Work directory belongs to a different packet or destination')
    else:
        require(not (work / 'git').exists(), 'Use a new dedicated work directory')
        state = {'identity': identity, 'phase': 'validated'}
        write_json(state_path, state)
    api = API(work)
    if args.submit:
        prs = api.call('repos/' + args.upstream + '/pulls?' + urlencode(
            {'state': 'all', 'head': args.fork.split('/')[0] + ':' + branch, 'base': 'main', 'per_page': 100}))
        require(len(prs) < 100, 'Ambiguous PR history; inspect this branch manually')
        require(len(prs) <= 1, 'Multiple PRs use this branch; inspect their states before submitting')
        if prs:
            receipt = verify_pr(api, args.upstream, args.fork, branch, packet, prs[0]['number'], state.get('commit'))
            write_json(work / 'receipt.json', receipt)
            return receipt
    git = Git(work, args.upstream, args.fork.split('/')[0], args.object_cache)
    current = git.fetch_main()
    git.audit_base(current, packet)
    if 'commit' not in state:
        state.update(git.make_commit(current, packet), phase='prepared')
        write_json(state_path, state)
    git.audit_commit(state['base'], state['commit'], packet)
    if not args.submit:
        return {'status': 'prepared_local_commit', **state, 'current_upstream': current, 'remote_mutation': False}
    ref_path = 'repos/' + args.fork + '/git/ref/heads/' + quote(branch, safe='/')
    ref = api.call(ref_path, allow_missing=True)
    require(ref is None or ref['object']['sha'] in (state['base'], state['commit']),
            'Submission branch has changed; refusing to overwrite it')
    if ref is None:
        state['phase'] = 'creating_branch'
        write_json(state_path, state)
        api.call('repos/' + args.fork + '/git/refs', 'POST',
                 {'ref': 'refs/heads/' + branch, 'sha': state['base']})
        ref = api.call(ref_path)
        require(ref['object']['sha'] == state['base'], 'Created branch does not point to audited base')
    if ref['object']['sha'] != state['commit']:
        state['phase'] = 'pushing_commit'
        write_json(state_path, state)
        git.run('-c', 'pack.threads=1', '-c', 'push.negotiate=false', 'push', '--porcelain',
                'https://github.com/' + args.fork + '.git', state['commit'] + ':refs/heads/' + branch)
    require(api.call(ref_path)['object']['sha'] == state['commit'], 'Remote commit readback differs')
    state['phase'] = 'creating_pr'
    write_json(state_path, state)
    body += '\n\nSource-set-SHA256: `' + packet['digest'] + '`\nSubmission commit: `' + state['commit'] + '`\n'
    created = api.call('repos/' + args.upstream + '/pulls', 'POST',
                       {'title': args.title, 'body': body, 'base': 'main',
                        'head': args.fork.split('/')[0] + ':' + branch, 'head_repo': args.fork.split('/')[1],
                        'draft': False, 'maintainer_can_modify': True})
    receipt = verify_pr(api, args.upstream, args.fork, branch, packet, created['number'], state['commit'])
    state.update(phase='submitted', pr=created['number'])
    write_json(state_path, state)
    write_json(work / 'receipt.json', receipt)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packet', type=Path, required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--prepare', action='store_true', help='Read upstream and prepare a local commit; no remote writes')
    mode.add_argument('--submit', action='store_true', help='Publish the reviewed packet and create/reuse its PR')
    parser.add_argument('--upstream', default='lefttosolve2/open-math-agents')
    parser.add_argument('--fork')
    parser.add_argument('--branch')
    parser.add_argument('--expected-digest')
    parser.add_argument('--title')
    parser.add_argument('--body-file', type=Path)
    parser.add_argument('--work-dir', type=Path)
    parser.add_argument('--object-cache', type=Path, help='Optional existing local Git objects directory, used read-only')
    args = parser.parse_args()
    try:
        packet = validate_packet(args.packet)
        result = submit(args, packet) if args.prepare or args.submit else {'status': 'offline_plan', **packet['summary']}
        print(json.dumps(result, ensure_ascii=False, indent=2))
    except (Stop, OSError, KeyError, TypeError, ValueError) as exc:
        print('STOP: ' + str(exc), file=sys.stderr)
        return 2
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
