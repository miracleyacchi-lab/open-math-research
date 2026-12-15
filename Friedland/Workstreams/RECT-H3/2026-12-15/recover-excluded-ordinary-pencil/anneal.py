import sys
sys.path.insert(0,"../multi-donor-chunks-and-full-windows")
sys.path.insert(0,"../h3_g39")
from packing import *
import random,math

def attempt(A,B,C,num=1200,seed=0):
    L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
    M=[m]*(s-q)+[m+1]*q;K=[2*B-v for v in M];D=[v-B for v in M]
    if B<2*k or r-C<(k-1)//2:return
    rng=random.Random(seed)
    p=list(range(1,s))+[0]; # partial permutation
    # estimate and allocate full edges randomly
    F=[];d=[]
    for h in range(s):
        choices=[g for g in range(s) if g not in (h,p[h])];rng.shuffle(choices)
        f=set();dr=D[h]
        for g in choices:
            if dr>=K[g]-2:f.add(g);dr-=K[g]-2
        F.append(f);d.append(dr)
    def eval(F,p,d):
        out=[];old=[]
        for g in range(s):
            j=p.index(g);fs=[h for h in range(s) if g in F[h]];l=C-M[g]-sum(M[h] for h in fs)
            N=r-M[g]-sum(M[h] for h in fs)-M[j]
            cap=M[j]*min(d[j]+2,K[g])+2*N
            out.append(max(0,K[g]*l-cap))
            Z=F[j]-set(fs+[g,j]);old.append(max(0,K[g]*l-cap+2*sum(M[h] for h in Z)))
        return sum(out),sum(old),out
    score,old,_=eval(F,p,d)
    for it in range(num):
        if score==0:
            if old>0:return M,F,p,d,eval(F,p,d)
            return
        h=rng.randrange(s);F0=F[h].copy();d0=d[h];p0=p.copy()
        if rng.random()<0.10:
            j=rng.randrange(s)
            if j==h or p[j] in F[h] or p[h] in F[j] or p[j]==h or p[h]==j:continue
            p[j],p[h]=p[h],p[j]
        else:
            g=rng.randrange(s)
            if g==h or g==p[h]:continue
            if g in F[h]:F[h].remove(g);d[h]+=K[g]-2
            else:
                if d[h]<K[g]-2:
                    if not F[h]:continue
                    v=rng.choice(tuple(F[h]));F[h].remove(v);d[h]+=K[v]-2
                if d[h]<K[g]-2:F[h]=F0;d[h]=d0;continue
                F[h].add(g);d[h]-=K[g]-2
        sc,ol,_=eval(F,p,d)
        T=max(0.1,(m/3)*(1-it/num))
        if sc<=score or rng.random()<math.exp((score-sc)/T):score,old=sc,ol
        else:F[h]=F0;d[h]=d0;p=p0
    if score==0 and old>0:return M,F,p,d,eval(F,p,d)

if __name__=='__main__':
    rng=random.Random(20261215);co=Counter();best={}
    # Focus on variable-full-degree threshold, avoid enormous exhaustive scan.
    for i in range(14000):
        A=2*rng.randint(3,11);B=rng.randint(6,100);C=rng.randint(A+B-1,(A-1)*(B-1)-1)
        L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
        if not q or B<2*k or find(A,B,C):continue
        if (m+1-B)//max(1,k-3)==(m-B)//max(1,k-2):continue
        sol=attempt(A,B,C,800,seed=i)
        if sol:
            neg,t=negative(A,B,C);tag=(s,neg);co[tag]+=1
            if tag not in best or A*B*C<best[tag][0]:
                best[tag]=(A*B*C,(A,B,C),r,de,sol);print('found',tag,best[tag],flush=True)
    print(co,best)
