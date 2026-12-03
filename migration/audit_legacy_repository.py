#!/usr/bin/env python3
"""Read-only inventory of the legacy fork. Never fetch objects, delete or push refs."""
import argparse
import collections
import json
import os
from pathlib import Path
import re
import subprocess

FORK = 'miracleyacchi-lab/open-math-agents'
URL = 'https://github.com/' + FORK + '.git'
SHA = re.compile(r'[0-9a-f]{40}')
PROTECTED = {
    'main': 'default branch',
    'reduction/erdos1052-h2-r2-forest-3fcc99e': 'upstream PR #169273',
    'reduction/friedland-seven-square-r1-20261201': 'upstream PR #169348',
    'research/erdos1052-shared-ledger': 'historical ledger and references',
    'research/friedland-shared-ledger': 'historical ledger and references',
}
SUBMITTED = {
    'reduction/erdos1052-h2-r2-forest-3fcc99e': '1a2101e6b3a825c81fa03d9e12a48ce3e400ed95',
    'reduction/friedland-seven-square-r1-20261201': '8d17c3c15051e77a943e28d1aa026e2736fbb73d',
}
ENV = dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_OPTIONAL_LOCKS='0',
           GIT_TERMINAL_PROMPT='0', GH_PROMPT_DISABLED='1', GH_NO_UPDATE_NOTIFIER='1')


def run(argv, timeout=60):
    try:
        p = subprocess.run(argv, env=ENV, stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, 'timeout'
    except OSError:
        return None, 'command unavailable'
    if p.returncode:
        status = re.search(rb'HTTP [1-5][0-9]{2}', p.stderr)
        return None, status.group().decode() if status else f'exit {p.returncode}'
    return p.stdout, None


def refs(raw, remote=False):
    result = {}
    if raw is None:
        return result
    for line in raw.decode('utf-8').splitlines():
        a, b = line.split('\t')
        ref, sha = (b, a) if remote else (a, b)
        if not SHA.fullmatch(sha) or not ref.startswith('refs/') or ref in result:
            raise ValueError('Invalid or repeated ref')
        result[ref] = sha
    return result


def inventory(old, offline=False):
    def git(*args):
        return run(['git', '-C', str(old), *args])
    root, err = git('rev-parse', '--show-toplevel')
    if err:
        raise ValueError('Legacy checkout is not available')
    report = {'mode': 'read-only; no deletion authorized', 'repository': FORK,
              'offline': offline, 'limitations': ['No complete PR dependency graph or backup proof.',
              'Local object size is not GitHub server storage.',
              'No branch is certified safe to delete by this report.']}
    def scalar(*args):
        out, error = git(*args)
        return {'value': out.decode('utf-8').strip() if out is not None else None,
                'error': error}
    report['local'] = {
        'shallow': scalar('rev-parse', '--is-shallow-repository'),
        'origin_promisor': scalar('config', '--get', 'remote.origin.promisor'),
        'origin_filter': scalar('config', '--get', 'remote.origin.partialclonefilter'),
    }
    obj, err = git('count-objects', '-v')
    report['local']['object_counts_kib'] = {'error': err, 'metrics': {}}
    if obj is not None:
        for line in obj.decode('utf-8').splitlines():
            key, sep, value = line.partition(': ')
            if sep and re.fullmatch(r'[0-9]+', value):
                report['local']['object_counts_kib']['metrics'][key] = int(value)
    raw, error = git('for-each-ref', '--format=%(refname)%09%(objectname)',
                     'refs/heads', 'refs/remotes')
    local = refs(raw)
    report['local']['ref_count'] = len(local)
    report['local']['refs_error'] = error
    main = local.get('refs/remotes/origin/main') or local.get('refs/heads/main')
    widths = {}
    if main:
        for directory in ('', 'reductions', 'proofs', 'statements', 'diagnostics', 'tools', 'data'):
            data, err = git('ls-tree', '-z', main + (':' + directory if directory else ''))
            widths[directory or '/'] = {'entries': data.count(b'\0') if data is not None else None,
                                         'error': err}
    report['local']['tree_widths'] = {'commit': main, 'directories': widths}
    if offline:
        return report
    raw, error = run(['git', 'ls-remote', '--refs', '--heads', URL])
    report['remote_refs_error'] = error
    if error:
        return report
    remote = refs(raw, remote=True)
    heads = {k[len('refs/heads/'):]: v for k, v in remote.items() if k.startswith('refs/heads/')}
    report['remote_head_count'] = len(heads)
    report['remote_prefix_counts'] = dict(collections.Counter(k.split('/')[0] for k in heads))
    report['local_main_matches_remote'] = main == heads.get('main') if main else None
    report['known_submission_heads'] = {k: {'expected': v, 'observed': heads.get(k),
                                             'match': heads.get(k) == v} for k, v in SUBMITTED.items()}
    projection = '[.[] | {number,head:.head.ref,head_sha:.head.sha,head_repo:.head.repo.full_name,base:.base.ref,draft}]'
    raw, error = run(['gh', 'api', '--method', 'GET', 'repos/' + FORK + '/pulls',
                      '-f', 'state=open', '-F', 'per_page=100', '--jq', projection])
    report['fork_open_prs_error'] = error
    prs = json.loads(raw) if raw is not None else []
    report['fork_open_prs'] = prs
    report['fork_pr_page_may_be_truncated'] = error is not None or len(prs) >= 100
    protected = dict(PROTECTED)
    for pr in prs:
        if pr.get('head_repo') == FORK and pr.get('head'):
            protected[pr['head']] = f"open fork PR #{pr['number']}"
    report['branches'] = [
        {'branch': branch, 'sha': sha,
         'local_tracking_ref_matches': local.get('refs/remotes/origin/' + branch) == sha,
         'classification': 'PROTECT' if branch in protected or branch.startswith(('reduction/', 'proof/', 'statement/', 'oma/')) else 'HOLD_UNVERIFIED',
         'reason': protected.get(branch, 'submission-style ref' if branch.startswith(('reduction/', 'proof/', 'statement/', 'oma/')) else 'archive and PR dependencies not fully audited')}
        for branch, sha in sorted(heads.items())
    ]
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--old', type=Path, required=True)
    parser.add_argument('--offline', action='store_true')
    args = parser.parse_args()
    print(json.dumps(inventory(args.old.resolve(), args.offline), ensure_ascii=True, indent=2))


if __name__ == '__main__':
    main()
