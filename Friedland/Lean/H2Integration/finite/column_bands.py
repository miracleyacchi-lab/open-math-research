"""Emit a two-band check for a v4 coefficient table with unchanged operands."""
import re,json,argparse,hashlib
from pathlib import Path
from compact_units import masks

def digest(data):return hashlib.sha256(data).hexdigest()
def compact(n):
    # The full chunks form a finite geometric sum. The last partial chunk
    # occupies exactly 10*(n % s) bits at offset 39*s*(n // s).
    body=[]
    for shift,mask in masks(n):
        s=shift//29
        q,r=divmod(n,s)
        step=1<<(39*s)
        small=((1<<(10*s))-1)*((step**q-1)//(step-1))+((1<<(10*r))-1)*step**q
        if small!=mask:raise ValueError('Digit expansion mismatch')
        body.append(f'  let y := (y ||| (y <<< {shift})) &&& stretchMask {n} {s}\n')
    return '''def stretchMask (n s : Nat) : Nat :=
  let b := 2^(39*s)
  (2^(10*s)-1)*((b^(n/s)-1)/(b-1)) + (2^(10*(n%s))-1)*b^(n/s)
def expand (y:Nat) : Nat :=
'''+''.join(body)+'  y\n'

def emit(original):
    if not original.startswith('import LinearDot\n'):raise ValueError('Expected LinearDot input')
    claim=re.search(r'^theorem proof : (.*) = true :=',original,re.M)[1]
    fields=claim.split()
    module=re.search(r'^namespace (.*)$',original,re.M)[1]
    if fields[0]=='check':
        width=int(fields[1]); u=width; helper='InverseBands'
        step=f'invRows {width} a x';join=f'invJoin {width} a x';end=f'inverse {width} a x'
        if claim!=f'check {width} a x':raise ValueError(claim)
    else:
        u,v,width=map(int,fields[1:4]);helper='ColumnBands'
        step=f'rows {v} a x y';join=f'join {u} {v} a x y';end=f'product {u} {v} {width} a x y'
        if claim!=f'productCheck {u} {v} {width} a x y':raise ValueError(claim)
    orig='def expand (y:Nat) : Nat :=\n'+''.join(
        f'  let y := (y ||| (y <<< {s})) &&& {hex(m)}\n' for s,m in masks(width))+'  y\n'
    if original.count(orig)!=1:raise ValueError('Unexpected original expansion')
    body=original.split('theorem ',1)[0].replace(orig,compact(width)).replace('import LinearDot\n','import '+helper+'\n')
    if body.split('def a :')[1]!=original.split('theorem ',1)[0].split('def a :')[1]:
        raise ValueError('Changed array')
    left=width//2
    right=width-left
    if left<=0:raise ValueError(width)
    parts=[]
    for s,k,name in [(0,left,'firstBand'),(left,right,'lastBand')]:
        f=f'(ColumnBands.{step} {s} {k})'
        def blocks(start,n):
            block=f'{name}_{start}_{n}'
            goal=f'Interval.holds {f} {start} {n} = true'
            if n<=24:
                proof='by decide +kernel'
            else:
                i=n//2
                l=blocks(start,i)
                r=blocks(start+i,n-i)
                proof=f'Interval.glue {f} {start} {i} {n-i} {l} {r}'
            parts.append(f'theorem {block} : {goal} := {proof}\n')
            return block
        root=blocks(0,u)
        parts.append(f'theorem {name} : scan {f} {u} = true := Interval.close {f} {u} {root}\n#print axioms {name}\n')
    body+=''.join(parts)
    return body+f'''theorem proof : {claim} = true :=
  ColumnBands.{end}
    (ColumnBands.{join} 0 {left} {right} firstBand lastBand)
#print axioms proof
end {module}
'''

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('original',type=Path)
    ap.add_argument('out',type=Path)
    a=ap.parse_args()
    ref=Path(__file__).resolve().parents[1]/'records/integration/square_groups/number_sources.json'
    h=json.loads(ref.read_bytes())['modules'][a.original.stem]['source']
    raw=a.original.read_bytes()
    if digest(raw)!=h:raise ValueError('Unrecognized source')
    out=emit(raw.decode()).encode()
    with (a.out/a.original.name).open('xb') as f:f.write(out)
    print(a.original.stem,len(raw),len(out),digest(out))
