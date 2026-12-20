"""Emit (start,stop) slices of physical evidence from the original 980 archive.
Does not claim the evidence has been checked in Lean. No failed exploratory seeds.
The extractor refuses changed archived inputs and never silently overwrites an artefact."""
from pathlib import Path
from hashlib import sha256
import argparse, subprocess

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('binary',type=Path)
p.add_argument('archive',type=Path)
p.add_argument('out',type=Path)
p.add_argument('start',type=int)
p.add_argument('stop',type=int)
a=p.parse_args()
assert 0<=a.start<a.stop<=980
raw=a.archive.read_bytes()
assert sha256(raw).hexdigest()=='99bc14e8eb9d0e7be4d2bce4dfeb8b42c08756dc5ae54d61b1ebab019d7682ba'
rows=raw.splitlines(keepends=True)
assert len(rows)==980
a.out.mkdir(parents=True,exist_ok=True)
for i,row in enumerate(rows[a.start:a.stop],a.start):
    x,y,z,E,seed,lag,peak,columns=map(int,row.split())
    output=a.out/f'{i:04d}-{x}-{y}-{z}.rows'
    if output.exists(): raise FileExistsError(output)
    rr=subprocess.run([str(a.binary.resolve()),'--archived'],
                      input=f'{x} {y} {z} {seed} {lag}\n'.encode(),
                      capture_output=True,check=True)
    assert rr.stdout==row,(i,rr.stdout,row)
    assert rr.stderr.startswith(b'kernel pairs 0\n')
    with output.open('xb') as f: f.write(rr.stderr)
    print(i,x,y,z,columns,len(rr.stderr),sha256(rr.stderr).hexdigest(),flush=True)
