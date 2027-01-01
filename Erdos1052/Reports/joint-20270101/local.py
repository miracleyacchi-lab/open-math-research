from joint import *
def run(d,ban):
    N=3**d
    M=2**(N.bit_length()-1)
    z=F(N-M,N+M)
    L=sum(2*z**i/i for i in range(1,26,2))
    R=L+F(3,3**27)
    states=[((),(),d,F(0),F(0))]
    X=128
    for p in range(5,X+1,2):
        if not prime(p) or p in ban:continue
        v=odd(p+1)
        t=p+1;k=0
        while t%3==0:t//=3;k+=1
        l,r=loglo(p),loghi(p)
        states+=[(s+(p,),tuple(x for x in u if v%x)+(p,),j-k,a+l,b+r) for s,u,j,a,b in states if j>=k and prod(u)%v==0 and a+l<R]
    print(d,len(states))
    poss={s:set(u) for s,u,j,a,b in states}
    for lam in [0,1,5,10,20,40,80,150,250,500,1000]:
        w=F(lam,100000)
        @lru_cache(None)
        def extra(p,X):
            if p>10000:return F(1,p-1)
            K=min(2*p,512)
            ans=F(2,max(K*p-2,X))
            for k in range(2,K,2):
                r=k*p-1
                if r>X and odd(k)==1 and prime(r):
                    j=0
                    while k%3==0:k//=3;j+=1
                    ans=max(ans,loghi(r)+extra(r,r)-j*w)
            return ans
        T=F(1,2**97)+F(6,2**18)+F(6,3**13)
        for i in range(1,19):
            for j in range(min(13,d+1)):
                p=2**i*3**j-1
                if p>X and p not in ban and prime(p):T+=max(0,loghi(p)+extra(p,p)-j*w)
        states=[(s,u,j,a,b) for s,u,j,a,b in states if b+T+sum(extra(p,X) for p in u)+j*w>=L]
        for s,u,j,a,b in states:
            room=b+T+sum(extra(p,X) for p in u)+j*w-L
            poss[s]={p for p in poss[s] if extra(p,X)<=room}
    print(len(states),set.intersection(*(set(s) for s,u,j,a,b in states)) if states else None,flush=True)
    print("blocked",sorted({p for p in range(5,X+1,2) if prime(p) and p not in ban}-set().union(*(poss[s] for s,u,j,a,b in states))),"minbudget",min(j for s,u,j,a,b in states),flush=True)
for d,b in [(5,[31,61]),(5,[23,137,547]),(8,[7,17,67,83,331,661]),(9,[5,7,13,17,19,103,617,398581]),(14,[5,7,11,13,23,31,131,389,2851,101917])]:run(d,b)
