"""Optional identity audit for the historical artifacts, not a proof import.

Run with the Lean build tree(s) on LEAN_PATH. Exact source and object
hashes describe this run. Rebuilding with different paths or flags may
change object identities. Source paths are optional via --sources.
"""
from pathlib import Path
from hashlib import sha256
import argparse,os,re

def verify(directory,look,stem):
    seen=set()
    for line in (directory/('PROJECT_'+stem+'_SHA256')).read_text().splitlines():
        sha,fn=line.split()
        match=next((d/fn for d in look if (d/fn).is_file()),None)
        if stem=='SOURCE':
            obj=next((d/Path(fn).with_suffix('.olean') for d in look if (d/Path(fn).with_suffix('.olean')).is_file()),None)
            if obj and obj.with_suffix('.lean').is_file():match=obj.with_suffix('.lean')
        if not match:raise ValueError(f"missing file {fn}")
        h=sha256()
        with match.open('rb') as f:
            while chunk:=f.read(2**20):h.update(chunk)
        if h.hexdigest()!=sha:raise ValueError(f"wrong {stem} hash for {fn}")
        seen.add(Path(fn).stem)
    return seen

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--dir',type=Path,default=Path(__file__).resolve().parent)
    ap.add_argument('--sources',action='store_true')
    opts=ap.parse_args()
    d=opts.dir
    paths=[Path(p) for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    order=(d/'PROJECT_ORDER').read_text().splitlines()
    if not(len(order)==len(set(order))==159 and order[-1]=='NarrowFinal28'):
        raise ValueError("not a complete, unique terminal order")
    done=set()
    for line in (d/'PROJECT_IMPORTS.tsv').read_text().splitlines():
        n,ds=line.split('\t')
        if n!=order[len(done)] or not {m for m in ds.split(',')if m}<=done:
            raise ValueError("non-topological project dependency manifest")
        done.add(n)
    if done!=set(order):raise ValueError("incomplete dependency manifest")
    log=d/'all159-closure.log'
    if log.is_file():
        names=re.findall(r'^project (\S+)$',log.read_text(),re.M)
        if set(names)!=done or len(names)!=len(done):raise ValueError('wrong binary import closure')
    if verify(d,paths,'OBJECT')!=done:raise ValueError("wrong set of objects")
    if opts.sources and verify(d,paths,'SOURCE')!=done:raise ValueError("wrong set of sources")
    print('Order and object hashes OK:',len(done),'modules; sources checked:',opts.sources)

if __name__=='__main__':main()
