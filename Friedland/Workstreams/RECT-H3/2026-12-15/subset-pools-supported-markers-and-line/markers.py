import sys
sys.path.insert(0,'../h3_g39');sys.path.insert(0,'../multi-donor-chunks-and-full-windows')
from explore import *

def pure(A,B,C,ret=False):
    L,s,R,m,q,de,D,k,ell=fmt(A,B,C)
    if not q or min(A,B)<5:return
    M=[m]*(s-q)+[m+1]*q;K=[2*B-v for v in M];ell=[C-v for v in M];D=[v-B for v in M]
    # conservative cap to satisfy global-span for every possible receiver
    cap=[min(D[h], M[h]-max(ell)) for h in range(s)]
    if min(cap)<0:return
    need=[]
    for g in range(s):
        l=ell[g];a=max(0,K[g]*l-2*(R-M[g]));
        if not a:need.append(0);continue
        if l<=2:return
        need.append(min(K[g],(a+l-3)//(l-2)))
    # mark ordinary loss for marker labels in same target; common-line gate
    if any(need[g]<K[g] and R-M[g]-need[g]-ell[g]<(K[g]-need[g]-1)//2 for g in range(s)):return
    if sum(need)>sum(cap) or any(need[g]>sum(cap)-cap[g] for g in range(s)):return
    if ret:return M,K,ell,D,cap,need
    return True
if __name__=='__main__':
    co=Counter();best={};allbest=[]
    for A in range(6,81,2):
        for B in range(5,121):
            for C in range(A+B-1,min((A-1)*(B-1),3*B+1)):
                sol=pure(A,B,C,True)
                if not sol:continue
                co['all']+=1
                if find(A,B,C):continue
                co['outside window']+=1
                neg,t=negative(A,B,C);co['negative outside window']+=neg
                if neg:
                    key=(A//2,t);v=(A*B*C,A,B,C,sol)
                    if key not in best or v<best[key]:best[key]=v
    print(co)
    for key,v in sorted(best.items()):print(key,v)

def flow(cap,needs,allowed):
    s=len(cap);n=2*s+2;src=2*s;sink=src+1
    adj=[[] for _ in range(n)];C=[[0]*n for _ in range(n)]
    def ed(i,j,c):
        adj[i].append(j);adj[j].append(i);C[i][j]=c
    for h in range(s):
        ed(src,h,cap[h]);ed(s+h,sink,needs[h])
        for g in allowed[h]:ed(h,s+g,cap[h])
    got=0;need=sum(needs)
    if sum(cap)<need:return
    while got<need:
        prev=[-1]*n;prev[src]=src;todo=[src]
        for v in todo:
            for w in adj[v]:
                if prev[w]<0 and C[v][w]>0:prev[w]=v;todo.append(w)
            if prev[sink]>=0:break
        if prev[sink]<0:return
        f=need-got;v=sink
        while v!=src:f=min(f,C[prev[v]][v]);v=prev[v]
        v=sink
        while v!=src:C[prev[v]][v]-=f;C[v][prev[v]]+=f;v=prev[v]
        got+=f
    return [{g:C[s+g][h] for g in allowed[h] if C[s+g][h]} for h in range(s)]

def markgate(A,B,C,M,F,with_single=True):
    L,s,R,m,q,de,D,k,ell=fmt(A,B,C);K=[2*B-v for v in M];D=[v-B for v in M];d=[D[h]-sum(K[g]-2 for g in F[h]) for h in range(s)]
    if min(d)<0:return
    S=[[h for h in range(s) if g in F[h]] for g in range(s)];ell=[C-M[g]-sum(M[h] for h in S[g]) for g in range(s)];N=[R-M[g]-sum(M[h] for h in S[g]) for g in range(s)]
    need=[]
    for g in range(s):
        l,k,n=ell[g],K[g],N[g];v=None
        if l<=0:need.append(0);continue
        for u in range(k+1):
            kp=k-u
            if kp==0:v=u;break
            if kp*l>2*n-(1 if with_single else 2)*u:continue
            if with_single:
                z=min(u,kp-1);line=z+(kp-1-z)//2
                if n-l<line:continue
            else:
                if n-u-l<(kp-1)//2:continue
            v=u;break
        if v is None:return
        need.append(v)
    if sum(need)<2:return
    allowed=[];cap=[]
    for h in range(s):
        gs=[g for g in range(s) if h!=g and g not in F[h] and need[g] and 0<ell[g]<M[h]]
        allowed.append(gs);cap.append(max(0,min(d[h],M[h]-max(ell[g] for g in gs))) if gs else 0)
    sol=flow(cap,need,allowed)
    if sol is not None:return sol,ell,N,d,cap,need

def scan():
    from random import Random
    rng=Random(20261215);co=Counter();best={}
    for it in range(50000):
        A=2*rng.randint(3,20);B=rng.randint(5,60);C=rng.randint(A+B-1,(A-1)*(B-1)-1)
        L,s,R,m,q,de,D,k,ell=fmt(A,B,C)
        if not q:continue
        M=[m]*(s-q)+[m+1]*q;K=[2*B-v for v in M];D=[v-B for v in M]
        # full-out regular or random max budget
        if it%2:
            w=rng.randrange(0,min(s-1,(min(D)//max(1,max(K)-2)))+1)
            F=[{(h+j)%s for j in range(1,w+1)} for h in range(s)]
        else:
            F=[]
            for h in range(s):
                gs=[g for g in range(s) if g!=h];rng.shuffle(gs);d=D[h];fs=set()
                for g in gs:
                    if d>=K[g]-2 and rng.random()<.9:fs.add(g);d-=K[g]-2
                F.append(fs)
        sol=markgate(A,B,C,M,F)
        if sol is None:continue
        sol0=sol[0];split=any(len(x)>1 for x in sol0);co['pass']+=1;co['split']+=split
        if split:
            neg,t=negative(A,B,C);tag=(neg,find(A,B,C) is None)
            co[tag]+=1
            v=(A*B*C,A,B,C,M,[sorted(x) for x in F],sol)
            if tag not in best or v[0]<best[tag][0]:best[tag]=v;print('found',tag,v,flush=True)
    print(co,best,flush=True)
