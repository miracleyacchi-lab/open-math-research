from random import Random
P=65537
from check import verify
def collect(j,t,q,seed=0,kind=0,attempts=240,verbose=True):
    R=Random(10000*j+1000*t+q+seed)
    p=[0,-1]+[4*i for i in range(1,j-1)]
    m=q//2;H=m//2;seams=H,H+m
    def band(k):return int(k>=H)+int(k>=H+m)
    E=R.sample(range(H+2,H+m-2),t) if not kind else [m+kind*(k-t//2) for k in range(t)]
    P0={(v+w)%q for v in p for w in range(2) if (v+w)%q}
    D=P0|set(E);s=2*j+t-2;n=2*j*s+2
    if len(D)!=s or any(x in D for x in seams):return
    C=sorted(set(range(q))-D)
    def test(e,k):
        for l in p:
            z=k+e-l
            if z%q in seams or band(z%q)!=band(k)+1-2*(z//q):return False
        return True
    M=[(e,k) for e in E for k in C if k not in seams and test(e,k) and k]
    R.shuffle(M);M=[(e,0) for e in E]+M
    if not all(test(e,0) for e in E):return
    X=[[1<<R.randrange(4) for _ in E]for _ in p]
    Z=[[1<<R.randrange(4) for k in range(q)]for _ in p]
    V=[[1<<R.randrange(4) for k in range(q)]for _ in p]
    for W in V:
        for u in seams:
            for d in range(-1,max(p)+2):
                W[u+d]=1
    pre={}
    for i,l in enumerate(p):
        for r in range(j):
            if r==i:continue
            for b in [0,1]:
                F=[0];Dg=[]
                for k in range(q):
                    v=(k+l+b)%q
                    ratio=(Z[r][k]*V[r][v]*pow(Z[i][k]*V[i][v],-1,P))%P if k in C else 0
                    Dg.append(ratio)
                for z in Dg+Dg:F.append(F[-1]+z)
                pre[i,r,b]=F,Dg
    def column(e,k):
        v=[]
        Xs=[X[i][E.index(e)]*Z[i][k]*V[i][(e+k)%q] % P for i in range(j)]
        for i,l in enumerate(p):
            x=Xs[i]
            v.extend(x*int(e==f) for f in E)
            v.extend(x*int((u-k)%q<e-l) for u in sorted(D))
            for r in range(j):
                if i==r:continue
                for b in [0,1]:
                    H0,Ds=pre[i,r,b]
                    v.append(x*(H0[k+e-l]-H0[k]-(1-b)*Ds[k])%P)
        v.append(Xs[0]*int(k!=0 and (-k)%q<e))
        assert len(v)==n-1
        v.extend(Xs[0]*int(u!=k and (u-k)%q<e) for u in C if u)
        v.extend(Xs[i]*int((k!=0 or b) and (-k)%q<e-p[i]) for i in range(j)for b in [0,1] if i or b)
        v.extend(int(e==f and k==0) for f in E)
        return v
    g={};B=[];rest=[]
    for zc,(e,k) in enumerate(M):
        v=column(e,k)+[0]*(n-1);v[n-1+q+min(len(g),n-2)]=int(len(g)<n-1)
        for d,r in g.items():
            if not v[d]:continue
            a=v[d];v=[(x-a*y)%P for x,y in zip(v,r)]
        h=next((d for d in range(n-1) if v[d]),None)
        if h is None:
            if len(g)==n-1:
                rest.append(((e,k),v[n-1:n-1+q],v[-n+1:]))
                if len(rest)>=attempts:break
            continue
        a=pow(v[h],-1,P);g[h]=[x*a%P for x in v]
        B.append((e,k))
    if not rest:return
    score=lambda r:sum(bool(z) for z in r[1])
    def mix(v,u,i):
        (z,b,c)=v;(w,a,d)=u
        k=c[i]*pow(d[i],-1,P)%P
        f=[(x-k*y)%P for x,y in zip(c,d)]
        f[i]=(-k)%P
        return (z,[(x-k*y)%P for x,y in zip(b,a)],f)
    for step in range(n):
        current=max(rest,key=score);z,b,c=current
        if score(current)==q:
            data={"q":q,"p":p,"E":E,"free":sorted(B+[z]),"Z":Z,"V":V,"X":X}
            verify(data,True)
            return data
        pvt=None;best=score(current)
        for u in sorted(rest,key=score,reverse=True):
            add=sum(bool(y) and not x for x,y in zip(b,u[1]))
            if add+score(current)<=best:continue
            used={}
            for x,y in zip(b,u[1]):
                if x and y:
                    ratio=x*pow(y,-1,P)%P;used[ratio]=used.get(ratio,0)+1
            for i in range(t,n-1):
                if not c[i] or not u[2][i]:continue
                ratio=c[i]*pow(u[2][i],-1,P)%P
                gain=score(current)+add-used.get(ratio,0)
                if gain>best:pvt=(u,i);best=gain
                if ratio not in used:break
        if pvt is None:break
        u,i=pvt
        B[i]=u[0]
        rest=[mix(v,u,i)for v in rest if v is not u]
    if verbose:print(q,len(M),len(g),"/",n-1,"best",score(current),"of",q,"steps",step,"miss",[h for h,x in enumerate(b)if not x][:12],flush=True)

