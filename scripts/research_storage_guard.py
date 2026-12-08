#!/usr/bin/env python3
"""Read-only storage guard for a staged research commit or a commit range.
Policy budgets are project defaults, not GitHub limits. No network, writes,
deletions, history rewrites, or changes to the Lean verification target.
Usage: python3 scripts/research_storage_guard.py [--base HEAD] [--head COMMIT]
Without --head the staged index is checked. Run in the research repository.
"""
import argparse
import subprocess
import sys

MAX_NEW_FILE = 512 * 1024
MAX_BLOB_TOTAL = 2 * 1024 * 1024
MAX_LARGE_LEDGER_APPEND = 32 * 1024
FORBIDDEN_ENDINGS = ('.zip', '.tar', '.tar.gz', '.tgz', '.7z', '.rar', '.olean', '.ilean', '.o', '.a', '.so', '.dll', '.exe', '.npz', '.npy', '.bin')
FORBIDDEN_DIRS = {'.lake', '__pycache__', '.cache', 'node_modules'}

def git(*args):
    return subprocess.check_output(['git',*args])

def size(oid):
    return int(git('cat-file','-s',oid))

def check(base,head):
    args=['diff','--raw','--no-abbrev','--no-renames','-z']
    if not head:args+=['--cached',base]
    else:args += [base,head]
    raw=git(*args).split(b'\0'); errors=[]; warnings=[]; counted={}
    if raw[-1]!=b'':raise RuntimeError('unexpected git diff encoding')
    raw.pop()
    if len(raw)%2:raise RuntimeError('unexpected git diff record count')
    for h,p in zip(raw[::2],raw[1::2]):
        oldmode,newmode,oldoid,oid,status=h.decode('ascii').lstrip(':').split()
        path=p.decode('utf-8','surrogateescape'); parts=path.lower().split('/')
        if status=='D':continue
        if newmode not in ('100644','100755'):
            errors.append(f'nonregular file: {path}');continue
        if oid==oldoid:continue
        n=size(oid); counted.setdefault(oid,n)
        if any(x in FORBIDDEN_DIRS for x in parts) or path.lower().endswith(FORBIDDEN_ENDINGS):
            errors.append(f'generated archive/cache/binary in Git: {path}')
        if n>MAX_NEW_FILE:
            # Existing ledgers may receive small append-only additions while
            # transitioning to immutable small notes. Never waive total budget.
            if status=='M' and path.endswith('/LEDGER.md'):
                before=git('cat-file','blob',oldoid);after=git('cat-file','blob',oid)
                if after.startswith(before) and n-len(before)<=MAX_LARGE_LEDGER_APPEND:
                    warnings.append(f'large existing ledger append: {path}; use small immutable records')
                    continue
            errors.append(f'blob exceeds {MAX_NEW_FILE} bytes: {path} ({n})')
    total=sum(counted.values())
    if total>MAX_BLOB_TOTAL:errors.append(f'changed distinct blob bytes exceed {MAX_BLOB_TOTAL}: {total}')
    print(f'NEW_OR_CHANGED_DISTINCT_BLOBS={len(counted)}\nUNCOMPRESSED_BLOB_BYTES={total}')
    for w in warnings:print('WARN:',w)
    for e in errors:print('STOP:',e)
    print('STORAGE_GUARD_'+('FAILED' if errors else 'PASSED'))
    return int(bool(errors))

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--base',default='HEAD');p.add_argument('--head');a=p.parse_args()
    try:return check(a.base,a.head)
    except (subprocess.CalledProcessError,ValueError,RuntimeError) as e:print('STOP:',e,file=sys.stderr);return 2
if __name__=='__main__':sys.exit(main())
