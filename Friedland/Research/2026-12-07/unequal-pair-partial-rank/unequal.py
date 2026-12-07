import numpy as np
from verify import rank
from itertools import product

def expected(b,c,counts,h,single=None):
    r0=sum(counts)+(single or 0); r=r0+h
    assert all(2<=t<=min(b,c) and r0-t>=t*max(b-t,c-t) for t in counts)
    out=sum(max(0,2*b*c-(b+c-2)*t-2*r) for t in counts)
    if single is not None:out+=max(0,(b-single)*(c-single)-(r-single))
    return out

def test(p,b,c,counts,h,single,seed):
    a=2*len(counts)+(single is not None); rng=np.random.default_rng(seed)
    A=np.eye(a,dtype=np.int64); B=np.eye(b,dtype=np.int64); C=np.eye(c,dtype=np.int64); rows=[]
    for i,t in enumerate(counts+([] if single is None else [single])):
        for j in range(t):
            x=np.zeros(a,dtype=np.int64)
            if i==len(counts):x[-1]=1
            else:x[2*i:2*i+2]=[1,j+1]
            y=rng.integers(0,p,b); z=rng.integers(0,p,c)
            rows.extend(np.einsum('ai,j,k->aijk',A,y,z).reshape(a,-1))
            rows.extend(np.einsum('i,bj,k->bijk',x,B,z).reshape(b,-1))
            rows.extend(np.einsum('i,j,ck->cijk',x,y,C).reshape(c,-1))
    for _ in range(h):
        y=rng.integers(0,p,b);z=rng.integers(0,p,c)
        rows.extend(np.einsum('ai,j,k->aijk',A,y,z).reshape(a,-1))
    got=a*b*c-rank(np.asarray(rows),p)
    want=expected(b,c,counts,h,single)
    assert got==want,(p,b,c,counts,h,single,got,want)
    print('UNEQUAL',p,(a,b,c),counts,single,h,got,flush=True)

if __name__=='__main__':
    cases=[(6,7,[5,6,5],0,None),(7,7,[4,5,5,5],1,None),(7,8,[5,6,6,6],2,None),(6,6,[4,5,5],1,3),(7,7,[5,5,6],2,3),(7,8,[5,6,6,6],1,4),(8,9,[6,6,7,7],3,4),(8,8,[5,6,6,6],0,4),(8,8,[5,5,6,6],2,5),(7,8,[6,7,7],0,2)]
    n=0
    for p in [1009,1013]:
        for j,(b,c,counts,h,single) in enumerate(cases):
            try: expected(b,c,counts,h,single)
            except AssertionError:print('OUTSIDE ASSUMPTION',b,c,counts,h,single);continue
            test(p,b,c,counts,h,single,852+j);n+=1
    print('PASS',n)
