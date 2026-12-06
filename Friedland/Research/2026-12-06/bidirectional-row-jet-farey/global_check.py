"""Direct actual Gale kernels for selected global examples and their partial partitions."""
from check import null,rank
from arithmetic import neighbors,bound
from math import gcd,lcm
import numpy as np
from collections import Counter

def matrix(Ks,G,p):
    return np.vstack([np.hstack([G[a,i]*K%p for i,K in enumerate(Ks)]) for a in range(len(G))])

for p in (1009,1013):
    rng=np.random.default_rng(2026120622+p);C=Counter()
    for u,v,n,r in [(5,16,28,48),(5,17,30,51),(6,10,20,36),(9,9,32,54)]:
        t=r-n;S=u+v-2;d=u*v-r-S;D=S+d
        lo,hi=neighbors(u,S,d);B=bound(r,t,S,d,lo,hi);g=lcm(gcd(r,u),gcd(r,v),gcd(r,n));assert 0<B<g
        X=rng.integers(0,p,(r,u));Y=rng.integers(0,p,(r,v));H=null(np.einsum('ri,rj->rij',X,Y).reshape(r,u*v),p)
        assert H.shape[1]==D
        F=H.T.reshape(D,u,v);Ks=[]
        for i in range(r):
            A=np.vstack([(F@Y[i]).T,(X[i]@F).T])%p;K=null(A,p);assert K.shape[1]==d;Ks.append(K)
        a,b=lo;c,e=hi;x=c*r-e*t;y=b*t-a*r
        start=0;loss=0
        for L,K,count in [(b,a,x),(e,c,y)]:
            for _ in range(count):
                G=rng.integers(0,p,(K,L));A=matrix(Ks[start:start+L],G,p);rho=rank(A,p)
                assert rho==min(L*d,K*D);loss+=L*d-rho;start+=L;C['blocks']+=1
        assert start==r and loss==B
        G=rng.integers(0,p,(t,r));assert rank(G,p)==t
        full=rank(matrix(Ks,G,p),p);assert full==r*d
        print('global',p,(u,v,n),r,'partition loss',loss,'G',g,'dense',full,flush=True)
        C['formats']+=1
    print('total',p,dict(C),flush=True)
