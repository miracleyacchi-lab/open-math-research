#!/usr/bin/env python3
"""Stage local-only bundles first; later delete only verified, unchanged refs.
Uses the existing cached cleanup module. No network in --archive mode.
No new clone, checkout, or toolchain setup. Deletion is SHA-leased and atomic.
"""
import argparse
import json
import os
from pathlib import Path
from datetime import datetime, timezone
import tempfile
from urllib.parse import quote
import cleanup_legacy_research_cached as core


def configure(repo, cache):
    upstream = core.check_repo(repo)
    if core.git(cache, 'remote', 'get-url', 'origin').decode().strip() != core.FORK_URL:
        raise core.Stop('Unexpected cache origin')
    obj = Path(core.git(cache, 'rev-parse', '--path-format=absolute', '--git-path', 'objects').decode().strip()).resolve()
    if not obj.is_dir():
        raise core.Stop('Cache object directory missing')
    core.ENV['GIT_ALTERNATE_OBJECT_DIRECTORIES'] = str(obj)
    return upstream


def save(directory, records):
    temp = directory / 'MANIFEST.tmp'
    temp.write_text(json.dumps(records, indent=2) + '\n', encoding='utf-8')
    temp.replace(directory / 'MANIFEST.json')


def archive(repo, cache):
    # Reject every Git transport, including accidental lazy fetches.
    core.ENV['GIT_ALLOW_PROTOCOL'] = ''
    upstream = configure(repo, cache)
    stamp = datetime.now(timezone.utc).strftime('%Y%m%d-%H%M%S')
    directory = Path(tempfile.mkdtemp(prefix='legacy-staged-' + stamp + '-', dir=Path.home()))
    print('BACKUP_DIRECTORY', directory, flush=True)
    records = []
    save(directory, records)
    for branch, tip in core.CANDIDATES.items():
        if branch in core.PROTECTED:
            continue
        try:
            r = core.backup(repo, directory, branch, tip, upstream)
            if sum(x['bundle_bytes'] for x in records) + r['bundle_bytes'] > core.MAX_TOTAL:
                print('STOP_TOTAL_LIMIT', flush=True)
                break
            records.append(r)
            save(directory, records)
            print('BACKUP_OK', branch, r['bundle_bytes'], flush=True)
        except (core.Stop, OSError, ValueError) as exc:
            print('SKIP_UNVERIFIED', branch, str(exc), flush=True)
    print('ARCHIVE_COMPLETE', len(records), '/', len(core.CANDIDATES), flush=True)
    print('MANIFEST', directory / 'MANIFEST.json', flush=True)
    print('NO_REMOTE_CHANGES', flush=True)


def exact_head(branch):
    # Exact REST ref, no ls-remote or broad matching-refs query.
    ref = 'refs/heads/' + branch
    endpoint = 'repos/' + core.FORK + '/git/ref/heads/' + quote(branch, safe='/')
    v = json.loads(core.call(['gh', 'api', '--method', 'GET', endpoint], timeout=30))
    if not isinstance(v, dict) or v.get('ref') != ref:
        raise core.Stop('Unexpected ref response: ' + branch)
    obj = v.get('object', {})
    sha = obj.get('sha', '')
    if obj.get('type') != 'commit' or not core.SHA.fullmatch(sha):
        raise core.Stop('Unexpected ref object: ' + branch)
    return sha


def verified(repo, directory, r, upstream):
    branch, tip, base = r['branch'], r['tip'], r['base']
    if branch in core.PROTECTED or core.CANDIDATES.get(branch) != tip:
        raise core.Stop('Invalid candidate in manifest')
    if not core.SHA.fullmatch(base):
        raise core.Stop('Invalid prerequisite in manifest')
    path = (directory / tip / 'research.bundle').resolve()
    if path != Path(r['bundle']).resolve() or not path.is_relative_to(directory):
        raise core.Stop('Unexpected bundle path')
    if path.stat().st_size != r['bundle_bytes'] or core.sha256(path) != r['bundle_sha256']:
        raise core.Stop('Bundle size or checksum mismatch')
    core.git(repo, 'merge-base', '--is-ancestor', base, upstream)
    core.git(repo, 'bundle', 'verify', str(path), timeout=120)
    if core.git(repo, 'bundle', 'list-heads', str(path)).decode().strip() != tip + ' refs/heads/' + branch:
        raise core.Stop('Bundle head mismatch')


def delete(repo, manifest):
    upstream = core.check_repo(repo)
    directory = manifest.parent.resolve()
    records = json.loads(manifest.read_text(encoding='utf-8'))
    if not isinstance(records, list) or len(records) > len(core.CANDIDATES):
        raise core.Stop('Invalid manifest')
    if len({r['branch'] for r in records}) != len(records):
        raise core.Stop('Duplicate manifest branch')
    if not records:
        print('NO_REMOTE_CHANGES; no verified backups', flush=True)
        return
    keep = core.fork_pr_protection()
    ready = []
    for r in records:
        b = r['branch']
        try:
            verified(repo, directory, r, upstream)
            if b in keep or core.upstream_pr_exists(b):
                print('KEEP_PR', b, flush=True)
                continue
            if exact_head(b) != r['tip']:
                print('KEEP_CHANGED', b, flush=True)
                continue
            ready.append(r)
            print('READY', b, r['tip'], flush=True)
        except (core.Stop, OSError, ValueError) as exc:
            print('KEEP_UNVERIFIED', b, str(exc), flush=True)
    if not ready or input('Type DELETE to delete ONLY READY refs; Enter keeps all: ').strip() != 'DELETE':
        print('NO_REMOTE_CHANGES', flush=True)
        return
    keep = core.fork_pr_protection()
    for r in ready:
        b = r['branch']
        verified(repo, directory, r, upstream)
        if b in keep or core.upstream_pr_exists(b) or exact_head(b) != r['tip']:
            raise core.Stop('Deletion recheck failed: ' + b)
    leases = ['--force-with-lease=refs/heads/' + r['branch'] + ':' + r['tip'] for r in ready]
    specs = [':refs/heads/' + r['branch'] for r in ready]
    print('PUSH_BEGIN; failure/timeout may require checking remote state before retry', flush=True)
    try:
        out = core.git(repo, 'push', '--atomic', '--porcelain', '--no-follow-tags', '--recurse-submodules=no', *leases, core.FORK_URL, *specs, timeout=120)
    except core.Stop as exc:
        raise core.Stop('Push outcome not confirmed; retain backups; inspect remote refs before retry: ' + str(exc)) from exc
    print(out.decode('utf-8', 'replace'), flush=True)
    print('PUSH_SUCCEEDED', len(ready), 'refs; keep backups:', directory, flush=True)
    print('Server storage reclamation not confirmed', flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', type=Path, required=True)
    p.add_argument('--cache', type=Path)
    modes = p.add_mutually_exclusive_group(required=True)
    modes.add_argument('--archive', action='store_true')
    modes.add_argument('--delete-from', type=Path)
    a = p.parse_args()
    if a.archive:
        if a.cache is None:
            p.error('--archive requires --cache')
        archive(a.repo.resolve(), a.cache.resolve())
    else:
        delete(a.repo.resolve(), a.delete_from.resolve())


if __name__ == '__main__':
    try:
        main()
    except (core.Stop, OSError, ValueError, KeyError, TypeError) as exc:
        print('STOP:', str(exc), flush=True)
        raise SystemExit(1)
