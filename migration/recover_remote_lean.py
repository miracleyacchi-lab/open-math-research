#!/usr/bin/env python3
"""Fetch only the legacy plan's exact Git trees and Lean blobs via authenticated gh."""
import argparse
import base64
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess

from recover_legacy_lean import (
    MAX_FILES, MAX_BYTES, MAX_FILE_BYTES, ENV, git, safe_relative,
    blob_sha, checked_destination,
)

REPO = 'miracleyacchi-lab/open-math-agents'
SHA = re.compile(r'[0-9a-f]{40}')
MAX_REQUESTS = 240


class Missing(Exception):
    pass


class StopRemote(Exception):
    pass


def valid_sha(value):
    if not isinstance(value, str) or not SHA.fullmatch(value):
        raise ValueError('Invalid Git object SHA')
    return value


class API:
    def __init__(self):
        self.cache = {}
        self.requests = 0

    def get(self, endpoint):
        if endpoint in self.cache:
            return self.cache[endpoint]
        if self.requests >= MAX_REQUESTS:
            raise StopRemote('Request budget reached')
        self.requests += 1
        try:
            r = subprocess.run(['gh', 'api', '--method', 'GET',
                                f'repos/{REPO}/{endpoint}'], env=ENV,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               timeout=60)
        except (subprocess.TimeoutExpired, OSError) as exc:
            raise StopRemote(type(exc).__name__) from exc
        if r.returncode:
            err = r.stderr.decode(errors='replace')
            if 'HTTP 404' in err:
                raise Missing('HTTP 404: object or path unavailable')
            # Never retry throttling, authentication, or transport failures.
            code = re.search(r'HTTP [0-9]{3}', err)
            raise StopRemote(code.group(0) if code else 'gh api failed')
        value = json.loads(r.stdout)
        self.cache[endpoint] = value
        return value

    def commit(self, ref):
        if SHA.fullmatch(ref):
            return ref
        prefix = 'refs/remotes/origin/'
        if not ref.startswith(prefix):
            raise ValueError('Unsupported ref')
        branch = ref[len(prefix):]
        if not re.fullmatch(r'[A-Za-z0-9_./-]+', branch) or '..' in branch:
            raise ValueError('Unsafe branch')
        result = self.get('git/ref/heads/' + branch)
        if result['ref'] != 'refs/heads/' + branch or result['object']['type'] != 'commit':
            raise ValueError('Unexpected ref response')
        return valid_sha(result['object']['sha'])

    def tree(self, sha, recursive=False):
        valid_sha(sha)
        result = self.get('git/trees/' + sha + ('?recursive=1' if recursive else ''))
        if result.get('sha') != sha or result.get('truncated') is not False:
            raise Missing('Tree response incomplete or mismatched')
        return result['tree']

    def scoped_entries(self, commit, source):
        info = self.get('git/commits/' + commit)
        if info.get('sha') != commit:
            raise ValueError('Commit SHA mismatch')
        tree = valid_sha(info['tree']['sha'])
        entry = None
        for i, part in enumerate(source.parts):
            matches = [e for e in self.tree(tree) if e['path'] == part]
            if len(matches) != 1:
                raise Missing('Exact source path not found')
            entry = matches[0]
            if i < len(source.parts) - 1:
                if entry['type'] != 'tree' or entry['mode'] != '040000':
                    raise Missing('Source parent is not a tree')
                tree = valid_sha(entry['sha'])
        if entry['type'] == 'tree' and entry['mode'] == '040000':
            return [(source / safe_relative(e['path']), e)
                    for e in self.tree(valid_sha(entry['sha']), recursive=True)
                    if e['path'].endswith('.lean')]
        return [(source, entry)]

    def blob(self, entry):
        sha = valid_sha(entry['blob'])
        obj = self.get('git/blobs/' + sha)
        if (obj.get('sha') != sha or obj.get('size') != entry['bytes']
                or obj.get('encoding') != 'base64'):
            raise ValueError('Blob metadata mismatch')
        data = base64.b64decode(''.join(obj['content'].split()), validate=True)
        if len(data) != entry['bytes'] or blob_sha(data) != sha:
            raise ValueError('Blob bytes mismatch')
        data.decode('utf-8')
        return data


def collect(api, plan, root):
    if plan.get('version') != 1 or plan.get('source') != REPO:
        raise ValueError('Unexpected migration plan')
    selected, pending, missing = [], [], []
    total = 0
    stopped = None
    for group in plan['groups']:
        problem, label, ref = group['problem'], group['label'], group['ref']
        if problem not in ('Friedland', 'Erdos1052') or not re.fullmatch(r'[A-Za-z0-9_-]+', label):
            raise ValueError('Invalid destination group')
        source = safe_relative(group['path'])
        if source.parts[0] not in ('diagnostics', 'reductions'):
            raise ValueError('Source outside research scope')
        if not isinstance(group['count'], int) or not 0 < group['count'] <= MAX_FILES:
            raise ValueError('Invalid expected count')
        try:
            if stopped:
                raise Missing('Not attempted after: ' + stopped)
            commit = api.commit(ref)
            entries = []
            for path, obj in api.scoped_entries(commit, source):
                if not str(path).endswith('.lean'):
                    continue
                if path != source and source not in path.parents:
                    raise ValueError('Path outside approved scope')
                if obj['mode'] not in ('100644', '100755') or obj['type'] != 'blob':
                    raise ValueError('Not a regular Lean blob')
                size = obj['size']
                if not isinstance(size, int) or not 0 < size <= MAX_FILE_BYTES:
                    raise ValueError('Per-file size limit exceeded')
                suffix = path.name if path == source else str(path.relative_to(source))
                dest = f'{problem}/Lean/legacy/{label}/{suffix}'
                entries.append({'group': label, 'commit': commit, 'source': str(path),
                                'blob': valid_sha(obj['sha']), 'bytes': size, 'destination': dest})
            if len(entries) != group['count']:
                raise Missing(f"Expected {group['count']} Lean files, found {len(entries)}")
            group_bytes = sum(x['bytes'] for x in entries)
            if len(selected) + len(entries) > MAX_FILES or total + group_bytes > MAX_BYTES:
                raise ValueError('Global file/byte cap exceeded')
            names = [x['destination'] for x in selected + entries]
            if len(set(names)) != len(names):
                raise ValueError('Duplicate destination')
            group_pending = []
            for x in entries:
                target = checked_destination(root, x['destination'])
                if target.exists():
                    if not target.is_file():
                        raise ValueError('Destination is not a file')
                    data = target.read_bytes()
                    if len(data) != x['bytes'] or blob_sha(data) != x['blob']:
                        raise ValueError('Destination conflict: ' + x['destination'])
                else:
                    data = api.blob(x)
                group_pending.append((x['destination'], target, data))
            selected.extend(entries)
            pending.extend(group_pending)
            total += group_bytes
            print(f'GROUP_OK {label}: {len(entries)} files, {group_bytes} bytes', flush=True)
        except (Missing, StopRemote) as exc:
            if isinstance(exc, StopRemote):
                stopped = str(exc)
            missing.append({'group': label, 'ref': ref, 'path': str(source), 'reason': str(exc)})
            print(f'GROUP_INCOMPLETE {label}: {exc}', flush=True)
    return selected, pending, missing


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--new', type=Path, default=Path('.'))
    parser.add_argument('--apply', action='store_true')
    parser.add_argument('--stage', action='store_true')
    args = parser.parse_args()
    if args.stage and not args.apply:
        parser.error('--stage requires --apply')
    root = args.new.resolve()
    if git(root, 'rev-parse', '--is-inside-work-tree').strip() != b'true':
        raise ValueError('Destination is not a Git working tree')
    if args.stage and git(root, 'diff', '--cached', '--name-only', '-z'):
        raise ValueError('Existing staged changes; do not continue')
    plan = json.loads((root / 'migration/LEGACY_PLAN.json').read_text(encoding='utf-8'))
    api = API()
    selected, pending, missing = collect(api, plan, root)
    print(json.dumps({'files': len(selected), 'bytes': sum(x['bytes'] for x in selected),
                      'requests': api.requests, 'missing': missing}, indent=2))
    if not selected:
        print('NO_SOURCES_SELECTED; nothing written')
        return 2
    manifest = (json.dumps({'status': 'archived, not verified by this migration',
                            'source': REPO, 'files': selected, 'missing': missing},
                           sort_keys=True, indent=2) + '\n').encode()
    name = 'migration/remote-lean-' + hashlib.sha256(manifest).hexdigest()[:16] + '.json'
    target = checked_destination(root, name)
    if target.exists() and target.read_bytes() != manifest:
        raise ValueError('Manifest conflict')
    pending.append((name, target, manifest))
    if not args.apply:
        print('DRY_RUN_OK; nothing written')
        return 0
    for _, target, data in pending:
        if not target.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open('xb') as f:
                f.write(data)
        elif target.read_bytes() != data:
            raise ValueError('Destination changed during recovery')
    if args.stage:
        paths = [rel for rel, _, _ in pending]
        git(root, '-c', 'core.autocrlf=false', 'add', '--', *paths)
        actual = {}
        for line in git(root, 'ls-files', '--stage', '-z', '--', *paths).split(b'\0'):
            if line:
                meta, path = line.split(b'\t', 1)
                _, sha, stage = meta.decode().split()
                if stage != '0':
                    raise ValueError('Index conflict')
                actual[path.decode('utf-8')] = sha
        if actual != {rel: blob_sha(data) for rel, _, data in pending}:
            raise ValueError('Staged blob mismatch; do not commit')
        print(git(root, 'diff', '--cached', '--stat').decode(errors='replace'))
    print('ARCHIVE_MIGRATION_PARTIAL' if missing else 'ARCHIVE_MIGRATION_COMPLETE')
    print(name)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
