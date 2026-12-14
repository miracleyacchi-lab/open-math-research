"""Use the exact packed certificate, changing only the method of proving check."""
import re
from pathlib import Path
import argparse

def render(src,limit=0):
    pattern=r'(?m)^theorem proof : check (\d+) a x = true := [^\n]+\n#print axioms proof\n'
    m=list(re.finditer(pattern,src))
    if len(m)!=1 or limit<0:raise ValueError('Expected a single check theorem')
    n=int(m[0][1])
    if not re.match(r'import (NumericRows|Window)\n',src):raise ValueError('Expected numeric imports')
    head,sep,_=src.partition('theorem ')
    if not sep:raise ValueError('Expected theorem')
    if head.count('def a : Array Nat :=')!=1 or head.count('def x : Array Nat :=')!=1:
        raise ValueError('Missing certificate')
    tail=src[m[0].end():]
    lines=[re.sub(r'^import (NumericRows|Window)\n','import SparseDot\n',head)]
    def part(s,k):
        name=f'w{s}_{k}'
        if k<=limit:
            proof=f'Sparse.part_ok {n} a x {s} {k} (by decide +kernel)'
        else:
            half=k//2
            left=part(s,half)
            right=part(s+half,k-half)
            proof=f'join {n} a x {s} {half} {k-half} {left} {right}'
        lines.append(f'theorem {name} : window {n} a x {s} {k} = true := {proof}\n#print axioms {name}\n')
        return name
    if limit:
        root=part(0,n)
        proof=f'cover {n} a x {root}'
    else:
        proof=f'Sparse.check_ok {n} a x (by decide +kernel)'
    lines.extend([f'theorem proof : check {n} a x = true := {proof}\n#print axioms proof\n',tail])
    return ''.join(lines)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path)
    p.add_argument('target',type=Path)
    p.add_argument('--rows',type=int,default=0)
    a=p.parse_args()
    out=render(a.source.read_text(),a.rows)
    with a.target.open('x') as f:f.write(out)
