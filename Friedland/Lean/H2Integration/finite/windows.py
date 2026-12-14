"""Generate balanced kernel proof trees on the same two packed matrices.
The final statement is an equality over all rows. No window is assumed.
"""
import re
from pathlib import Path
import argparse
from emit_rows import sha

def proof(n,limit):
    lines=[]
    def part(start,len_):
        sym=f'w{start}_{len_}'
        if len_<=limit:
            why='by decide +kernel'
        else:
            m=len_//2
            lhs=part(start,m)
            rhs=part(start+m,len_-m)
            why=f'join {n} a x {start} {m} {len_-m} {lhs} {rhs}'
        lines.append(f'theorem {sym} : window {n} a x {start} {len_} = true := {why}\n#print axioms {sym}\n')
        return sym
    root=part(0,n)
    return ''.join(lines)+f'theorem proof : check {n} a x = true := cover {n} a x {root}\n'

def split(src,limit):
    if limit<=0:raise ValueError(limit)
    pattern=r'(?m)^theorem proof : check (\d+) a x = true := by decide \+kernel\n'
    if len(re.findall(pattern,src))!=1:raise ValueError('expected one compact proof')
    return re.sub(pattern,lambda m:proof(int(m[1]),limit),src.replace('import NumericRows\n','import Window\n',1))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('files',nargs='+',type=Path)
    p.add_argument('--rows',type=int,default=16)
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args()
    a.out.mkdir(exist_ok=True,parents=True)
    for f in a.files:
        dest=a.out/('Check'+f.name)
        src=split(f.read_text(),a.rows).replace('Friedland.Word.Numeric.'+f.stem,'Friedland.Word.Numeric.'+dest.stem)
        dest.write_text(src)
        print(dest.stem,len(src.encode()),sha(src.encode()))
if __name__=='__main__':main()
