"""Replay the 129 successful GF101 tile certificates using the exact original-row verifier."""
import itertools, json, sys
from pathlib import Path
from prior import run_tile
NORMAL=[(3,3),(21,30)]
LOW={v:max((7*v+2)//3,{1:5,2:6,3:8}.get(v,0)) for v in range(1,10)}
RESIDUAL=[(l,l+v) for v in LOW for l in range(LOW[v],LOW[v]+3)]+[(24,34),(25,35),(26,37),(28,40)]
def square_tiles():
    diag=[(b,b,t,t,True) for b,t in set(NORMAL+RESIDUAL)]
    cross=[(b,c,t,v,False) for (b,t),(c,v) in itertools.combinations_with_replacement(NORMAL,2)]+[(b,c,t,v,False) for (b,t),(c,v) in itertools.product(NORMAL,RESIDUAL)]
    return sorted(set(diag+cross))
def rect_tiles():
    return sorted(set([(b,b+e,t,t,True) for b,t in RESIDUAL if t%3 and (2*b+1)%3 for e in (1,2)]+[(3,c,t,0,False) for t in (4,5) for c in (1,2,3)]))
def cases():
    for name,tiles,base,retry in [('square',square_tiles(),2026121800,{30,50,59,80,81,93}),('rect',rect_tiles(),2026122800,{24,29,31,32})]:
        for i,args in enumerate(tiles):
            b,c,t,v,diag=args
            D=3*b*c-t*(b+c+1) if diag else 3*b*c-t*c-v*b
            yield name,i,args,base+100*i+int(i in retry),D
if __name__=='__main__':
    mode=sys.argv[1] if len(sys.argv)>1 else 'all'
    count=0
    for name,i,args,seed,D in cases():
        if mode not in ('all',name) and mode!=f'{name}:{i}':continue
        ok,d=run_tile(*args,101,seed)
        assert ok and d==D,(name,i,args,seed,d,D)
        count+=1;print('PASS',name,i,args,seed,D,flush=True)
    print('summary',count,flush=True)
    assert count>0
