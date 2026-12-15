from gate import *
from itertools import permutations

def run(N=30000):
    rng=Random(2026121542);co=Counter();best=None
    for it in range(N):
        s=rng.randrange(3,12);A=2*s;B=rng.randrange(5,50);C=rng.randrange(A+B-1,(A-1)*(B-1))
        L,s,r,m,q,*_=fmt(A,B,C)
        if not q:continue
        M=[m]*(s-q)+[m+1]*q;rng.shuffle(M);K=[2*B-v for v in M];D=[v-B for v in M]
        w=min(s-2,min(D)//max(1,max(K)-2))
        F=[{(h+j)%s for j in range(1,w+1)} for h in range(s)]
        d=[D[h]-sum(K[g]-2 for g in F[h]) for h in range(s)]
        if min(d)<0:continue
        n=[r-M[g]-sum(M[h] for h in range(s) if g in F[h]) for g in range(s)]
        l=[C-r+n[g] for g in range(s)]
        needs=[max(0,K[g]*l[g]-2*n[g]) for g in range(s)]
        if not any(needs) or sum(needs)>sum(d[h]*M[h] for h in range(s)):continue
        ass=[{} for _ in range(s)]
        for h in rng.sample(range(s),s):
            for j in range(d[h]):
                gs=[g for g in range(s) if g!=h and g not in F[h] and needs[g]>0]
                if not gs:break
                g=max(gs,key=lambda g:(needs[g],rng.random()))
                ass[h][g]=ass[h].get(g,0)+1;needs[g]-=max(1,min(l[g],M[h]-d[h]+1)-1)
        if not any(len(a)>1 for a in ass):continue
        if gate(A,B,C,M,F,ass):continue
        for _ in range(3):
            o=rng.sample(range(s),s);order=[o.index(g) for g in range(s)]
            v=gate(A,B,C,M,F,ass,order=order)
            if not v:continue
            co['new']+=1
            key=(A*B*C,A,B,C,M,[sorted(a) for a in F],ass,order,v)
            if best is None or key[0]<best[0]:best=key;print('found',best,flush=True)
            break
    print(co,'best',best,flush=True)
if __name__=='__main__':run()
