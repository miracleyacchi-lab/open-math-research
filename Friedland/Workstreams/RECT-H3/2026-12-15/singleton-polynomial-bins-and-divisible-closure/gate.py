from random import Random
from collections import Counter
from itertools import product
def bins(M,K,l,d):
    assert l>0 and M>0 and K>0 and 0<=d<M
    n=min(K,d+1)
    if l>=M or n==K or d==0:return None
    mm=min(M,(K*l+n-1)//n)
    assert mm>=l
    return [list(range(i//l,(min(i+mm,K*l)-1)//l+1)) for i in range(0,min(n*mm,K*l),mm)]
def exact(M,K,l,d):
    if l<=0:return True
    b=bins(M,K,l,d)
    return b is None or sum(map(len,b))<=M
def gate(A,B,C,M,w):
    R=sum(M);K=[B-m for m in M];F=[{(h+j)%A for j in range(1,w+1)} for h in range(A)]
    ds=[M[h]-1-sum(K[g]-1 for g in F[h]) for h in range(A)]
    if min(ds)<0:return
    ell=[C-sum(M[(g-j)%A] for j in range(w+1)) for g in range(A)]
    if w==A-1:return True if max(ell)<=0 else None
    for g in range(A):
        if ell[g]<=0:continue
        h=(g-w-1)%A;N=R-C+ell[g];d=ds[h]
        if not exact(M[h],K[g],ell[g],d):return
        if min(M[h]*min(K[g],d+1),K[g]*ell[g])+N-M[h]<K[g]*ell[g]:return
    return True
def standard(A,B,C):
    R=(A*B*C+A+B+C-3)//(A+B+C-2);m,q=divmod(R,A)
    return R,m,q
def choose(A,B,C):
    R,m,q=standard(A,B,C)
    if m<1 or m+bool(q)>=B:return
    words=[tuple((i+1)*q//A-i*q//A for i in range(A)),tuple([1,0]*min(q,A-q)+[int(q>A-q)]*(A-2*min(q,A-q))),tuple([0]*(A-q)+[1]*q)]
    for z in dict.fromkeys(words):
        M=[m+x for x in z]
        for w in sorted({max(0,min(A-1,(m-1)//max(1,B-m-1)-j)) for j in (-1,0,1,2)},reverse=True):
            if gate(A,B,C,M,w):return M,w
def uniform(A,B,C):
    R,m,q=standard(A,B,C)
    assert q==0 and m>B/2 and m<B
    k=B-m
    if k==1:return 'k=1'
    w=min(A-1,(m-1)//(k-1));assert w>=1
    ell=C-(w+1)*m;d=m-1-w*(k-1)
    assert gate(A,B,C,[m]*A,w)
    if w==A-1 or ell<=0:return 'full'
    if ell>=m or d==0:return 'previous'
    return 'new_gap'
if __name__=='__main__':
    co=Counter();best={};rng=Random(4902)
    for A in range(5,42):
      for B in range(5,45):
        if A==B:continue
        for C in range(A+B-1,(A-1)*(B-1)):
            R,m,q=standard(A,B,C)
            if q or m==B:continue
            k=uniform(A,B,C);co[k]+=1
            if k=='new_gap':
                z=(A*B*C,A,B,C,R,m)
                for label in ['all']+(['odd odd'] if A%2 and B%2 else []):
                    if label not in best or z<best[label]:best[label]=z
    print('uniform',co,best,flush=True)
    co=Counter();best={}
    for _ in range(35000):
        A=rng.randrange(5,55);B=rng.randrange(5,65);C=rng.randrange(A+B-1,(A-1)*(B-1))
        if A==B:continue
        R,m,q=standard(A,B,C)
        if q==0:continue
        ret=choose(A,B,C);co['sample nonuniform']+=1
        if ret:
            M,w=ret;co['passing']+=1;co['odd odd']+=bool(A%2 and B%2)
            for g in range(A):
                ell=C-sum(M[(g-j)%A] for j in range(w+1));h=(g-w-1)%A
                if w==A-1:continue
                d=M[h]-1-sum(B-M[(h+j)%A]-1 for j in range(1,w+1));K=B-M[g]
                if ell>0 and ell<M[h] and 0<d<K-1:
                    co['bin targets']+=1
                    key='odd odd' if A%2 and B%2 else 'other'
                    v=(A*B*C,A,B,C,R,M,w)
                    if key not in best or v<best[key]:best[key]=v;print('mixed bin',key,v,flush=True)
                    break
    print(co,best,flush=True)
