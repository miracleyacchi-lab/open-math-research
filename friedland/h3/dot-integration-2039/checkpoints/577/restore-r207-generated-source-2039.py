#!/usr/bin/env python3
"""Restore exact source-only archive to fresh directory; no Lean/rank."""
from pathlib import Path
from hashlib import sha256
import argparse,zipfile

WHOLE='ca712a301d7d72485ed79b90aceec0879d9ee60f3cc42abfa31f92ab3cfe79e0'
SIZE=28094830
def shafile(p):
    h=sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    return h.hexdigest()
def main():
    p=argparse.ArgumentParser();p.add_argument('archive',type=Path);p.add_argument('fresh',type=Path);a=p.parse_args()
    if a.archive.stat().st_size!=SIZE or shafile(a.archive)!=WHOLE:raise ValueError('whole immutable archive hash/size mismatch')
    a.fresh.mkdir(exist_ok=False)
    with zipfile.ZipFile(a.archive) as z:
        sums=z.read('SHA256SUMS').decode('utf8')
        entries={}
        for line in sums.splitlines():
            h,n=line.split('  ',1)
            q=Path(n)
            if q.is_absolute() or '..' in q.parts or n in entries:raise ValueError('unsafe/duplicate archive member')
            entries[n]=h
        if len(entries)!=342 or set(z.namelist())!=set(entries)|{'SHA256SUMS'} or len(z.namelist())!=343:raise ValueError('literal member set mismatch')
        for n,h in entries.items():
            b=z.read(n)
            if sha256(b).hexdigest()!=h:raise ValueError('member hash mismatch '+n)
            q=a.fresh/n;q.parent.mkdir(parents=True,exist_ok=True)
            with q.open('xb') as f:f.write(b)
        (a.fresh/'SHA256SUMS').write_text(sums)
    print('RESTORED exact 342 source/data members. No Lean or rank claim.')
if __name__=='__main__':main()
