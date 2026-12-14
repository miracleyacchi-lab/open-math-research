"""Certify each of the five ordered streams in bounded consecutive pieces."""
import argparse,json,re
from pathlib import Path
from panel_walk import transform
from emit_rows import HERE,decode
from panel_source import source

def segments(src,case,t,limit=32):
    if limit<1:raise ValueError(limit)
    text=transform(src,case,t)
    ns='_root_.Friedland.PanelWalk.'
    result=[]
    tags=iter(['leftLane','pivotLane','centerLane','outerLane','bottomLane'])
    def modify(m):
        prefix=next(tags)
        n=int(m['n'])
        if n<=limit:return m.group()
        f=m['f']
        arrays=m['arrays']
        result.append(f'def {prefix} := {ns}segment {f} {arrays}\n')
        def split(s,k):
            name=f'{prefix}At{s}Len{k}'
            if k<=limit:
                proof='by decide +kernel'
            else:
                j=k//2
                a=split(s,j)
                b=split(s+j,k-j)
                proof=f'{ns}adjacent {s} {j} {k-j} {a} {b}'
            result.append(f'theorem {name} : {prefix} {s} {k} = true := {proof}\n')
            return name
        root=split(0,n)
        return f'  · exact {ns}arrays {f} {n} {arrays} ({ns}start {root})\n'
    pattern=(r'  · exact '+re.escape(ns)+r'arrays (?P<f>\(α:=[^\n]+\n[^\n]+\n[^\n]+\n      [pj]Default) '
             r'(?P<n>\d+) (?P<arrays>[^\n]+?) \(by decide \+kernel\)\n')
    raw,count=re.subn(pattern,modify,text)
    if count!=5 or raw.count('theorem panel_ok')!=1:raise ValueError(('Unexpected panel',count))
    return 'import PanelSplit\n'+raw.replace('theorem panel_ok',''.join(result)+'\ntheorem panel_ok')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('case')
    p.add_argument('index',type=int)
    p.add_argument('out',type=Path)
    a=p.parse_args()
    rec=decode(json.loads((HERE/'templates61.json').read_bytes())[a.case])
    prior=json.loads((HERE.parent/'records/integration/inverses61.json').read_bytes())['results'][a.case]
    n,src=list(source(a.case,rec,prior))[a.index]
    with (a.out/(n+'.lean')).open('x') as f:f.write(segments(src,rec['case'],a.index))
