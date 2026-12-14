"""Certify unchanged coefficient arrays by reading four digits per recursive call.
The size obligation and each bounded row interval are kernel computations.
"""
import argparse,hashlib,json,re
from pathlib import Path

def emit(original,*,targets=False):
    if not original.startswith('import LinearDot\n'):raise ValueError('Expected LinearDot input')
    claim=re.search(r'^theorem proof : (.*) = true :=',original,re.M)[1]
    fields=claim.split()
    module=re.search(r'^namespace (.*)$',original,re.M)[1]
    if fields[0]=='check':
        if targets:raise ValueError('A unit calculation has no Schur target')
        u=v=int(fields[1])
        f=f'(ChunkDot.unit {u} a x)'
        close=f'ChunkDot.check_ok {u} a x'
        if claim!=f'check {u} a x':raise ValueError(claim)
    else:
        u,v,w=map(int,fields[1:4])
        f=f'(ChunkDot.row {w} a x y)'
        close=f'ChunkDot.product_ok {u} {v} {w} a x y'
        if claim!=f'productCheck {u} {v} {w} a x y':raise ValueError(claim)
    body=original.split('theorem ',1)[0].replace('import LinearDot\n','import ChunkDot\n')
    if targets:
        body=body.replace('import ChunkDot\n','import TargetChunks\n')
        f=f.replace('ChunkDot.row','TargetChunks.row')
        close=close.replace('ChunkDot.product_ok','TargetChunks.product_ok')
    parts=[f'theorem size_x : x.size = {v} := by decide +kernel\n#print axioms size_x\n']
    def blocks(s,n):
        name=f'part_{s}_{n}'
        limit=max(4,min(32,12288//max(1,v))) if fields[0]=="check" else max(2,min(8,6400//max(1,w)))
        if n<=limit:
            proof='by decide +kernel'
        else:
            k=n//2
            left=blocks(s,k)
            right=blocks(s+k,n-k)
            proof=f'Interval.glue {f} {s} {k} {n-k} {left} {right}'
        parts.append(f'theorem {name} : Interval.holds {f} {s} {n} = true := {proof}\n')
        return name
    root=blocks(0,u)
    return body+''.join(parts)+f'''theorem proof : {claim} = true :=
  {close} size_x (Interval.close {f} {u} {root})
#print axioms proof
end {module}
'''

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('original',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--targets',action='store_true')
    a=p.parse_args()
    ref=Path(__file__).resolve().parents[1]/'records/integration/square_groups/number_sources.json'
    h=json.loads(ref.read_bytes())['modules'][a.original.stem]['source']
    raw=a.original.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=h:raise ValueError('Unknown input')
    out=emit(raw.decode(),targets=a.targets).encode()
    with (a.out/a.original.name).open('xb') as f:f.write(out)
    print(a.original.stem,len(raw),len(out),hashlib.sha256(out).hexdigest())
