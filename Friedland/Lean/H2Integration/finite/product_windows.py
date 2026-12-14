"""Replace one large kernel reduction by a balanced tree of row intervals.
The names, dimensions, arrays and statement of the final product are unchanged.
"""
import re,argparse
from pathlib import Path

def split(src,limit):
    if limit<=0:raise ValueError(limit)
    pattern=r'(?m)^theorem proof : productCheck (\d+) (\d+) (\d+) a x y = true := by decide \+kernel\n'
    hits=re.findall(pattern,src)
    if len(hits)!=1 or not src.startswith('import RectRows\n'):raise ValueError('Expected an unsplit product')
    u,v,w=map(int,hits[0])
    predicate=f'(productRow {v} {w} a x y)'
    lines=[]
    def part(start,n):
        name=f'block_{start}_{n}'
        if n<=limit:proof='by decide +kernel'
        else:
            k=n//2
            left=part(start,k)
            right=part(start+k,n-k)
            proof=f'Interval.glue {predicate} {start} {k} {n-k} {left} {right}'
        lines.append(f'theorem {name} : Interval.holds {predicate} {start} {n} = true := {proof}\n#print axioms {name}\n')
        return name
    root=part(0,u)
    lines.append(f'theorem proof : productCheck {u} {v} {w} a x y = true := Interval.product {u} {v} {w} a x y {root}\n')
    return re.sub(pattern,''.join(lines),src.replace('import RectRows\n','import ProductWindow\n',1))

def identify(src,raw):
    if src==raw:return None
    lengths=re.findall(r'^theorem block_\d+_(\d+) : .* := by decide \+kernel$',src,re.M)
    if not lengths:raise ValueError('Missing interval checks')
    k=max(map(int,lengths))
    if split(raw,k)!=src:raise ValueError('Changed array, statement or interval proof')
    return k

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--rows',type=int,default=16)
    a=p.parse_args()
    src=a.source.read_text()
    s=split(src,a.rows)
    if identify(s,src) is None:raise ValueError('Unexpected identical source')
    with a.output.open('x') as f:f.write(s)
