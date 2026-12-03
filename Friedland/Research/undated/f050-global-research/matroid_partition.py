"""Exact independent-set partition of complete tripartite incidence columns.
This is the relaxed matroid problem, NOT a factorable Jacobian witness.
"""
import itertools, math, json, sys
from collections import deque
from pathlib import Path
import numpy as np
sys.path.insert(0,str(Path(__file__).parent.parent/'F049'))
from verify_F049 import rank, rr

def incidence(a,b,c):
    E=list(itertools.product(range(a),range(b),range(c)))
    M=np.zeros((a+b+c,len(E)),np.int64)
    for t,(i,j,k) in enumerate(E): M[[i,a+j,a+b+k],t]=1
    # drop one row from each of last two parts (two universal relations)
    return E,np.delete(M,[a+b-1,a+b+c-1],axis=0)

def partition(M,r,p):
    D,N=M.shape; groups=[[] for _ in range(r)]; owner=[-1]*N; cache={};aug=0
    def coords(g):
        if g in cache:return cache[g]
        G=groups[g];m=len(G)
        if m==0:
            R=np.ones(N,bool);C=np.zeros((0,N),np.int64)
        else:
            A=M[:,G];_,P=rr(A.T,p);assert len(P)==m
            S=A[P,:];R0,_=rr(np.hstack([S,np.eye(m,dtype=np.int64)]),p)
            assert np.array_equal(R0[:,:m],np.eye(m,dtype=np.int64))
            C=R0[:,m:]@M[P,:]%p
            R=np.any((A@C-M)%p!=0,axis=0)
        cache[g]=(R,C);return R,C
    for e in range(N):
        # Try adding directly, then shortest exchange path.
        terminal=None
        for g in range(r):
            if len(groups[g])==D:continue
            R,C=coords(g)
            if R[e]:terminal=(e,g);break
        parents={e:None}
        if terminal is None:
            Q=deque([e])
            while Q and terminal is None:
                u=Q.popleft()
                for g in range(r):
                    if owner[u]==g:continue
                    R,C=coords(g)
                    if R[u]:terminal=(u,g);break
                    for idx in np.flatnonzero(C[:,u]):
                        v=groups[g][idx]
                        if v not in parents:
                            parents[v]=(u,g);Q.append(v)
            if terminal is None:raise AssertionError(('no augmentation',e,len(parents),r,D))
            aug+=1
        u,g=terminal; moves=[(u,g)]
        while parents[u] is not None:
            u,g=parents[u];moves.append((u,g))
        affected=set()
        # Apply the shortest augmenting path simultaneously.
        for u,g in moves:
            old=owner[u]
            if old>=0:groups[old].remove(u);affected.add(old)
        for u,g in moves:groups[g].append(u);owner[u]=g;affected.add(g)
        for g in affected:
            cache.pop(g,None)
            assert rank(M[:,groups[g]],p)==len(groups[g]),('invalid exchange',e,moves,g)
    assert sorted(sum(groups,[]))==list(range(N))
    return groups,aug

if __name__=='__main__':
    cases=[(2,2,2),(3,3,3),(3,5,5),(3,7,7),(4,4,4),(4,4,6),(4,5,6),(4,5,8),(5,5,5),(5,5,7),(5,6,8),(5,7,16),(6,6,6),(6,6,14),(6,7,8),(6,8,12),(7,8,9),(8,8,8),(8,9,10)]
    allcert=[]
    for a,b,c in cases:
        E,M=incidence(a,b,c);D,N=M.shape;r=(N+D-1)//D
        G,aug=partition(M,r,1009)
        assert all(rank(M[:,g],1013)==len(g) for g in G)
        allcert.append({'format':[a,b,c],'r':r,'groups':[ [list(E[i]) for i in g] for g in G]})
        print('PARTITION',a,b,c,'r',r,'sizes',[len(g) for g in G],'exchange_paths',aug,'both_primes_verified',flush=True)
    Path(__file__).with_name('partitions.json').write_text(json.dumps(allcert,separators=(',',':'))+'\n')
