"""Prototype search for (9,63,65), not a Lean proof.
A (7 by 13) block grid with 3 labels per pair. One 9 by 9 by 5
prototype with B/C Vandermonde columns and the three own A tangents."""
import argparse, hashlib, itertools, json, random
from pathlib import Path
import numpy as np

P=547
I,J,S,A,B,C=7,13,3,9,9,5
ROWS=A*B*C
COLS=S*(A+I*B+J*C)

def prototype(x):
    m=np.zeros((ROWS,COLS),dtype=np.int64)
    for (i,j,k) in itertools.product(range(A),range(B),range(C)):
        row=(i*B+j)*C+k
        for s,item in enumerate(x['slots']):
            ar=j*C+k
            m[row,s*A+i]=(item['b'][j]*item['c'][k])%P
            ub=(item['u'][i]+item['w'][k])%I
            vc=(item['v'][i]+item['z'][j])%J
            m[row,S*A+(s*B+j)*I+ub]=(item['a'][i]*item['c'][k])%P
            m[row,S*(A+B*I)+(s*C+k)*J+vc]=(item['a'][i]*item['b'][j])%P
    return m

def pivots(m):
    x=m.copy()
    n=0
    ls=[]
    for j in range(x.shape[1]):
        c=np.flatnonzero(x[n:,j])
        if not c.size: continue
        k=n+int(c[0])
        if k != n: x[[k,n],:]=x[[n,k],:]
        x[n,j:]=(x[n,j:]*pow(int(x[n,j]),-1,P))%P
        x[n+1:,j:]=(x[n+1:,j:]-x[n+1:,j:j+1]*x[n:n+1,j:])%P
        n+=1
        ls.append(j)
        if n==x.shape[0]: break
    return ls

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--seed',type=int,default=230963)
    ap.add_argument('--tries',type=int,default=192)
    o=ap.parse_args()
    rng=random.Random(o.seed)
    best=0
    for t in range(o.tries):
        slots=[]
        common={nm:[rng.randrange(p) for _ in range(n)]
                for nm,p,n in [('u',I,A),('w',I,C),('v',J,A),('z',J,B)]}
        for _ in range(S):
            slots.append(common
                         | {nm:[rng.randrange(1,P) for _ in range(n)]
                            for nm,n in [('a',A),('b',B),('c',C)]})
        x=dict(shape=[A,I*B,J*C],p=P,blocks=[I,J],local=[A,B,C],r=I*J*S,trial=t,seed=o.seed,slots=slots)
        m=prototype(x)
        ix=pivots(m)
        if len(ix)>best:
            best=len(ix); print(f'trial={t} rank={best}/{ROWS}',flush=True)
        if len(ix)==ROWS:
            x['pivot_columns']=ix
            x['matrix_sha256_le_i64']=hashlib.sha256(m.astype('<i8').tobytes()).hexdigest()
            Path('witness.json').write_text(json.dumps(x,sort_keys=True,indent=2)+'\n')
            print('full prototype rank',flush=True); break

if __name__=='__main__': main()
