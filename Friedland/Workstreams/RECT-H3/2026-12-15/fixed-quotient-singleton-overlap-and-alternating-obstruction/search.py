import sys
from pathlib import Path
from random import Random
from collections import Counter
from math import ceil
sys.path.insert(0,str(Path(__file__).resolve().parent/'../h3_g49'))
from gate import standard,choose

def rho(M,K,d,p,l):
    if l<=0:return 0
    n=min(d+1,K)
    if l>=p or n in (1,K):return min(p*n,K*l)
    mm=min(p,(K*l+n-1)//n)
    width=sum((min(j+mm,K*l)-1)//l-j//l+1 for j in range(0,min(n*mm,K*l),mm))
    if width<=M:return min(p*n,K*l)
    if p==M==K and d==1 and l==2:return 2*M-M%2
    return None

def target(M,K,g,F,T,C,R):
    S=[h for h,f in enumerate(F) if f==g]
    H=[h for h,t in enumerate(T) if t==g]
    ell=C-M[g]-sum(M[h] for h in S);N=R-M[g]-sum(M[h] for h in S)
    if ell<=0:return 0,None
    k=K[g]
    chunks={}
    ds={h:M[h]-K[F[h]] for h in H}
    for h in H:
        m=M[h];d=ds[h];n=min(d+1,k)
        lam=m*n//k
        while lam:
            p=(k*lam+n-1)//n
            if rho(m,k,d,p,lam)==k*lam:break
            lam-=1
        chunks[h]=(lam,p) if lam else (0,0)
    best=k*ell-N;opt=None
    for main in [-1]+H:
        ls=sum(l for h,(l,p) in chunks.items() if h!=main)
        if ls>=ell:return 0,(ell,N,main,ls,0)
        ps=sum(p for h,(l,p) in chunks.items() if h!=main)
        rem=ell-ls;avail=N-ps
        if main!=-1:
            rr=rho(M[main],k,ds[main],M[main],rem)
            if rr is None:continue
            avail+=rr-M[main]
        gap=k*rem-avail
        if gap<best:best=gap;opt=(ell,N,main,ls,ps)
    return max(0,best),opt

def scan(A,B,C,rng,trials=400):
    R,m,q=standard(A,B,C);K0=B-m
    if not q or R%B==0 or m<K0 or m+1>=B or m>=2*(K0-2)+1:return
    M=[m+1]*q+[m]*(A-q);K=[B-x for x in M]
    def score(F,T):
        if any(M[h]<K[F[h]] or F[h]==h or T[h] in (h,F[h]) for h in range(A)):return 10**9
        return sum(target(M,K,g,F,T,C,R)[0] for g in range(A))
    F=[(h+1)%A for h in range(A)];T=[(h+2)%A for h in range(A)]
    s=score(F,T)
    for it in range(trials):
        if not s:
            detail=[target(M,K,g,F,T,C,R)[1] for g in range(A)]
            overlap=any(T[h]==T[F[h]] for h in range(A))
            multi=any(T.count(h)>1 for h in range(A))
            if multi and overlap:return M,F,T,detail
            # keep searching for a real overlapping pool 
        if it%200==0 and it>0:
            F=[rng.choice([j for j in range(A) if j!=h]) for h in range(A)]
            T=[rng.choice([j for j in range(A) if j not in (h,F[h])]) for h in range(A)]
            s=score(F,T)
        f=F[:];t=T[:];h=rng.randrange(A)
        if rng.randrange(2):f[h]=rng.choice([j for j in range(A) if j not in (h,t[h])])
        else:t[h]=rng.choice([j for j in range(A) if j not in (h,f[h])])
        ss=score(f,t)
        if ss<=s or rng.random()<.015:F,T,s=f,t,ss
if __name__=='__main__':
    rng=Random(5077);co=Counter();found=[]
    for i in range(1200):
        A=rng.randrange(5,10);B=rng.randrange(A+1,40);C=rng.randrange(A+B-1,min((A-1)*(B-1),A+B+30))
        ret=scan(A,B,C,rng,600)
        co['sample']+=1
        if ret:
            co['success']+=1
            if not choose(A,B,C) and not choose(B,A,C):
                co['outside 3 tested cyclic patterns']+=1
                if len(found)<12:
                    found.append((A,B,C,ret))
                    print(A,B,C,ret,flush=True)
    print(co,flush=True)
    import json
    Path(__file__).with_name('graphs.json').write_text(json.dumps(found))
