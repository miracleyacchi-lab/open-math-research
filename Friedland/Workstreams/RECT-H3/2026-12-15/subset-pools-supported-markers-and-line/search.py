import sys
sys.path.insert(0,'../h3_g39');sys.path.insert(0,'../multi-donor-chunks-and-full-windows')
from packing import *
import random,math,json

def pool_ok(H,F):
    H=set(H);seen=set()
    for h in H:
        if F[h]&H or F[h]&seen:return False
        seen|=F[h]
    return True

def local(R,M,K,C,g,F,p,d,detail=False):
    fs=[h for h in range(len(M)) if g in F[h]];ps=[h for h in range(len(M)) if p[h]==g];l=C-M[g]-sum(M[h] for h in fs);N=R-M[g]-sum(M[h] for h in fs+ps)
    if l<=0:return (0,0,None) if detail else 0
    k=K[g];B=(M[g]+k)//2
    caps={h:M[h]*min(d[h]+2,k) for h in ps};floors={h:a//k for h,a in caps.items()};rem={h:a%k for h,a in caps.items()}
    # line deficit only if some ordinary needed, gate uses main or no main
    def score(main,extra):
        lr=max(0,l-sum(floors[h] for h in ps if h!=main)-extra)
        P=caps[main] if main is not None else 0
        ret=max(0,k*lr-P-2*N)
        if P<k*lr and main is not None and M[main]+N-lr<(k-1)//2:ret+=k*lr
        return ret
    old=min(score(j,0) for j in ps+[None]);new=old;best=None
    if old==0 or B<2*k:return (new,old,best) if detail else new
    for j in ps+[None]:
        candidates=[h for h in ps if h!=j and rem[h]]
        for mask in range(1,1<<len(candidates)):
            H=[h for i,h in enumerate(candidates) if mask>>i&1]
            if len(H)<2 or not pool_ok(H,F):continue
            extra=sum(rem[h] for h in H)//k
            if extra==0:continue
            sc=score(j,extra)
            if sc<new:new=sc;best=(g,j,H,extra,l,N,caps)
    return (new,old,best) if detail else new

def get(A,B,C,num=2000,seed=0):
    L,s,R,m,q,de,D,k,ell=fmt(A,B,C);M=[m]*(s-q)+[m+1]*q;K=[2*B-v for v in M];D=[v-B for v in M]
    if B<2*k-2 or not q:return
    rng=random.Random(seed)
    p=[rng.choice([g for g in range(s) if g!=h]) for h in range(s)]
    F=[];d=[]
    for h in range(s):
        choices=[g for g in range(s) if g not in (h,p[h])];rng.shuffle(choices);f=set();dr=D[h]
        for g in choices:
            if dr>=K[g]-2:f.add(g);dr-=K[g]-2
        F.append(f);d.append(dr)
    def eval(F,p,d):
        vals=[local(R,M,K,C,g,F,p,d,True) for g in range(s)]
        return sum(z[0] for z in vals),sum(z[1] for z in vals),vals
    score,old,vals=eval(F,p,d)
    for it in range(num):
        if score==0 and old>0:return M,[sorted(f) for f in F],p,d,vals
        h=rng.randrange(s);F0=F[h].copy();d0=d[h];p0=p[h]
        if rng.random()<.25:
            opts=[g for g in range(s) if g!=h and g not in F[h]]+[None]
            p[h]=rng.choice(opts)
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
        sc,ol,vs=eval(F,p,d)
        T=max(.1,m*.25*(1-it/num))
        # prefer solutions with old deficit, but avoid selecting too many partial donors
        obj=score-.05*min(old,k);newobj=sc-.05*min(ol,k)
        if newobj<=obj or rng.random()<math.exp((obj-newobj)/T):score,old,vals=sc,ol,vs
        else:F[h]=F0;d[h]=d0;p[h]=p0
    if score==0 and old>0:return M,[sorted(f) for f in F],p,d,vals

if __name__=='__main__':
    rng=random.Random(20261215);co=Counter();ans=[]
    for i in range(18000):
        A=2*rng.randint(5,10);B=rng.randint(8,100);C=rng.randint(max(A+B-1,3*B), (A-1)*(B-1)-1)
        L,s,R,m,q,de,D,k,ell=fmt(A,B,C)
        if not q or B<2*k-2 or k<4:continue
        sol=get(A,B,C,1200,seed=i)
        if sol:
            neg,t=negative(A,B,C);ans.append([A,B,C,i,sol]);co[s,neg]+=1;print('found',A,B,C,'negative',neg,'seed',i,sol,flush=True)
            if len(ans)>=25:break
        if i%2000==0:print('i',i,co,flush=True)
    print(co,flush=True);open('examples.json','w').write(json.dumps(ans))
