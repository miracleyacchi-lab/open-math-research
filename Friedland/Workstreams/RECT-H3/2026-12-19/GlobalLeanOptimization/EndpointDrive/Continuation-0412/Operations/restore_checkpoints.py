#!/usr/bin/env python3
"""Restore digest-pinned checkpoint bytes without recompilation or overwrites."""
import argparse
import csv
import hashlib
from pathlib import Path
import re
import subprocess
import sys
from urllib.request import urlopen
from urllib.parse import quote

PREFIX=('Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/'
        'EndpointDrive/Continuation-0412/')
RAW='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'
PART=216000
VERIFY=Path(__file__).with_name('verify_batch.py')

def fetch(url):
    with urlopen(url,timeout=25) as r:
        return r.read(PART+1)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('index',type=Path)
    p.add_argument('destination',type=Path)
    p.add_argument('--only', default='',help='Regex filter on archive path')
    a=p.parse_args()
    a.destination.mkdir(parents=True,exist_ok=True)
    with a.index.open() as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    for row in rows:
        rel,commit,digest=row['archive'],row['commit'],row['archive_sha256']
        if not re.search(a.only,rel):
            continue
        if not re.fullmatch(r'[0-9a-f]{40}',commit) or not re.fullmatch(r'[0-9a-f]{64}',digest):
            p.error('unfixed commit or digest in index')
        path=Path(rel)
        if path.is_absolute() or '..' in path.parts:
            p.error('invalid archive path')
        size=int(row['bytes'])
        if not 0 < size < 32*1024**2:
            p.error('out-of-range archive size')
        target=a.destination/path
        target.parent.mkdir(parents=True,exist_ok=True)
        if not target.exists():
            url=RAW+commit+'/'+quote(PREFIX+rel)
            blobs=[fetch(url)] if size <= PART else [fetch(url+f'.part{i:02}') for i in range((size+PART-1)//PART)]
            data=b''.join(blobs)
            if len(data)!=size or hashlib.sha256(data).hexdigest()!=digest:
                p.error('missing/wrong fragment: '+rel)
            with target.open('xb') as f:
                f.write(data)
        subprocess.run([sys.executable, VERIFY, target, digest],check=True)
        print(rel,commit,digest,flush=True)
if __name__=='__main__':
    main()
