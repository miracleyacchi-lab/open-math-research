"""Both mixed arms: pair-pole incidence forest, exact GF(p) replay."""
from verify import np,core,rank,inv,evalF

def layout(s):
    d=2*s*(s-2);D=s*d;w=(d+3)//4
    if s%2: shifts=[0,1,2]+[4*j+b for j in range(1,(s-3)//2+1) for b in (0,1)];near=[1,2,0]+[j+1 if j%2 else j-1 for j in range(3,s)]
    else: shifts=[4*j+b for j in range(s//2) for b in (0,1)];near=[i^1 for i in range(s)]
    h=s//2
    if s==3: segments=[(i,) for i in range(s)]
    else:
        segments=[(i,i+h+s%2) for i in range(h)]+([(h,)] if s%2 else [])
    seg=lambda g: (min(shifts[i]//4 for i in g),max(shifts[i]//4 for i in g))
    segments.sort(key=seg);end=0;prevmax=0;events=[];intervals=[]
    for g in segments:
        lo,hi=seg(g);assert len(g)==1 or lo<hi
        start=end+max(0,prevmax-lo);end=start+w;prevmax=hi;intervals.append((g,start,end))
        for i in g:
            bit=(shifts[i]^shifts[near[i]])%4;assert bit
            pairs=[(4*j+b,4*j+(b^bit)) for j in range(start,end) for b in range(4) if b<(b^bit)]
            events.extend((i,t,h) for t,h in pairs[:d//2])
    L=end+prevmax;k=4*L;assert max(shifts)<k
    def add(t,u):return 4*((t//4+u//4)%L)+((t%4)^(u%4))
    def sub(t,u):return 4*((t//4-u//4)%L)+((t%4)^(u%4))
    H=np.array([[[sub(add(t,shifts[j]),shifts[i]) for j in range(s) if j!=i] for t in range(k)] for i in range(s)])
    assert len(events)==D//2
    parent=list(range(2*k));edges=[]
    def find(a):
        while parent[a]!=a:a=parent[a]
        return a
    for i,t,h in events:
        for t,h in ((t,h),(h,t)):
            assert sub(add(t,shifts[near[i]]),shifts[i])==h
            z=add(h,shifts[i]);assert z//4==t//4+shifts[near[i]]//4
            a,b=find(t),find(k+z);assert a!=b;parent[a]=b;edges.append((i,t,h,z))
    assert len(edges)==D
    return d,D,k,shifts,near,events,H,edges,add

def check(s,p,rng):
    C=core(s,p,rng);d,D,k,shifts,near,events,H,edges,add=layout(s);m=C['m'];S=s-1
    U=rng.integers(0,p,(s,k,m));V=rng.integers(0,p,(s,k,m));T0=[];direc=np.zeros((s,k),dtype=np.int64)
    for i in range(s):
        avail=np.array([v for v in range(0,p-1,2) if v not in C['T'][i] and v+1 not in C['T'][i]]);T0.append(rng.choice(avail,k,replace=False))
    T0=np.array(T0);T=T0.copy();edgeidx={}
    for i,t,h in events:T0[i,h]=T0[i,t];direc[i,h]=1
    T=(T0+direc)%p
    assert all(len(set(np.concatenate([T[i],C['T'][i]])))==k+C['n'] for i in range(s))
    for e,(i,t,h,z) in enumerate(edges):edgeidx[i,t]=e
    evmat=np.zeros((D,D),dtype=np.int64);inc=np.zeros((2*k,D),dtype=np.int64);A=np.zeros((2*k,D),dtype=np.int64)
    for i in range(s):
        js=[j for j in range(s) if j!=i];N=C['N'][i];colB=np.empty((k,S,S),dtype=np.int64);colH=np.empty((k,S,d),dtype=np.int64)
        wr=np.stack([-T[i],np.ones(k,dtype=np.int64)],axis=1)%p;cy=np.empty((k,S),dtype=np.int64);cz=np.empty((k,S),dtype=np.int64);hs={};
        for t in range(k):
            du=[(U[j,t]-U[i,t])%p for j in js];dv=[(V[j,t]-V[i,h])%p for j,h in zip(js,H[i,t])]
            B=np.array([C['QZ'][i]@v%p for v in dv]);cy[t]=C['QZ'][i]@C['z']%p@inv(B,p)%p;vals=[]
            for e,(h,u,v) in enumerate(zip(H[i,t],du,dv)):
                HH=evalF(N,u,v,p);z=add(h,shifts[i]);den=pow(int(T[i,h]-T[i,t])%p,-1,p)
                vals.append(-(HH[0]+T[i,h]*HH[1])*den%p);colH[h,e]=(HH[0]+T[i,t]*HH[1])*den%p;colB[h,e]=C['QY'][i]@u%p
                if (i,t) in edgeidx and js[e]==near[i]:hs[t]=HH
            A[t,i*d:(i+1)*d]=((C['x'][i]@wr[t])*(cy[t]@np.array(vals)%p)-C['x'][i]@evalF(N,U[i,t],C['z'],p))%p
        for h in range(k):
            cz[h]=C['QY'][i]@C['y']%p@inv(colB[h],p)%p;z=add(h,shifts[i]);A[k+z,i*d:(i+1)*d]=((C['x'][i]@wr[h])*(cz[h]@colH[h]%p)-C['x'][i]@evalF(N,C['y'],V[i,h],p))%p
        e=js.index(near[i])
        for idx,(ii,t,h,z) in enumerate(edges):
            if ii!=i:continue
            lam=int(T0[i,t]);v=(hs[t][0]+lam*hs[t][1])%p;evmat[idx,i*d:(i+1)*d]=v
            fac=int(C['x'][i]@np.array([-lam,1]))%p;den=int(direc[i,h]-direc[i,t]);assert abs(den)==1
            inc[t,idx]=-fac*int(cy[t,e])*den%p;inc[k+z,idx]=fac*int(cz[h,e])*den%p;assert inc[t,idx] and inc[k+z,idx]
    assert rank(evmat,p)==D and rank(inc,p)==D and rank(inc@evmat%p,p)==D
    assert rank(A,p)==D
    return D,k,2*s-2+k,2*s-2+k+s

if __name__=='__main__':
    for p in (10007,10009):
        for s in (4,5,6,7,8):
            rng=np.random.default_rng(20261208+s)
            for trial in range(100):
                try:D,k,seed,tail=check(s,p,rng);break
                except AssertionError:pass
            else:raise RuntimeError((s,p,'retry limit'))
            print(f'p={p} s={s} residual={D} block={k} evaluation_rank={D} forest_rank={D} actual_both_arm_rank={D} seed={seed} all_widths_from={tail} retries={trial}',flush=True)
    print('PASS')
