from improved import *
import random,math,json

def get(A,B,C,num,seed,level=2):
    L,s,R,m,q,de,D,k,ell=fmt(A,B,C);M=[m]*(s-q)+[m+1]*q;K=[2*B-v for v in M];D=[v-B for v in M]
    if not q:return
    rng=random.Random(seed)
    p=[rng.choice([g for g in range(s) if g!=h]) for h in range(s)];F=[];d=[]
    for h in range(s):
        choices=[g for g in range(s) if g not in (h,p[h])];rng.shuffle(choices);f=set();dr=D[h]
        for g in choices:
            if dr>=K[g]-2:f.add(g);dr-=K[g]-2
        F.append(f);d.append(dr)
    def evalg(g):
        new=gates(R,M,K,C,g,F,p,d,level)
        old=gates(R,M,K,C,g,F,p,d,level-1)
        return new,old
    vals=[evalg(g) for g in range(s)];score=sum(x[0] for x in vals);old=sum(x[1] for x in vals)
    for it in range(num):
        if score==0 and old>0:return M,[sorted(f) for f in F],p,d,details(A,B,C,M,F,p,d)
        h=rng.randrange(s);F0=F[h].copy();d0=d[h];p0=p[h]
        if rng.random()<.3:
            opts=[g for g in range(s) if g!=h and g not in F[h]]+[None];p[h]=rng.choice(opts)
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
        affect=F0|F[h]|{p0,p[h]};affect.discard(None)
        # a changed full recipient set may change pool eligibility at h's partial target;
        # the set affect includes it. Others' source data unchanged.
        vs={g:evalg(g) for g in affect}
        sc=score+sum(v[0]-vals[g][0] for g,v in vs.items());ol=old+sum(v[1]-vals[g][1] for g,v in vs.items())
        T=max(.05,m*.15*(1-it/num));obj=score-.15*min(old,2*k);newobj=sc-.15*min(ol,2*k)
        if newobj<=obj or rng.random()<math.exp((obj-newobj)/T):
            score,old=sc,ol
            for g,v in vs.items():vals[g]=v
        else:F[h]=F0;d[h]=d0;p[h]=p0
    if score==0 and old>0:return M,[sorted(f) for f in F],p,d,details(A,B,C,M,F,p,d)

if __name__=='__main__':
    rng=random.Random(123123);ans=[];co=Counter()
    for i in range(20000):
        A=2*rng.randint(5,12);B=rng.randint(6,32);C=rng.randint(A+B-1,(A-1)*(B-1)-1)
        L,s,R,m,q,de,D,k,ell=fmt(A,B,C)
        if not q or B<2*k-2 or k<4:continue
        sol=get(A,B,C,700,i,2)
        if sol:
            neg,t=negative(A,B,C);co[s,neg]+=1;ans.append([A,B,C,i,sol]);print('found',A,B,C,neg,i,sol,flush=True);open('pool_examples.json','w').write(json.dumps(ans))
            if len(ans)>=10:break
        if i%2000==0:print(i,co,flush=True)
    print(co,flush=True)
