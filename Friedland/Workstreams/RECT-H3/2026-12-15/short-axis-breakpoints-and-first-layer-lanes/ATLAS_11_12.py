import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np
import sys,json
p=1009
inv=[0]+[pow(i,-1,p) for i in range(1,p)]
def reduce(A,ker=True):
    # Panel Gaussian elimination over F_1009; only integers exactly represented by float64.
    m,n=A.shape
    assert max(m,n)<=20000 and A.dtype==np.float64
    M=np.hstack((A,np.eye(m))) if ker else A.copy()
    piv=[]; r=0
    for j in range(0,n,48):
        if r==m:break
        w=min(n-j,48)
        small=M[r:,j:j+w].copy()
        perm=np.arange(m-r)
        steps=[]
        h=0
        for l in range(w):
            col=small[h:,l]%p
            ids=np.flatnonzero(col)
            if not ids.size:continue
            i=h+ids[0]
            small[[i,h]]=small[[h,i]]
            perm[[i,h]]=perm[[h,i]]
            steps.append((l,inv[int(small[h,l]%p)]))
            small[h]=(small[h]%p*steps[-1][1])%p
            small[h+1:]-=(small[h+1:,l:l+1]%p)*small[h]
            piv.append(j+l)
            h+=1
            if h==m-r: break
        if not h:continue
        # Reconstruct reduced pivot rows by their h x h coordinate inverse.
        Q=M[r+perm[:h],j:].copy()
        labels=[l for l,v in steps]
        T=Q[:,labels].copy()
        I=np.eye(h)
        for s,(l,v) in enumerate(steps):
            assert T[s,s]%p*v%p==1
            I[s]=(I[s]%p*v)%p
            T[s]=(T[s]%p*v)%p
            z=(T[:,s:s+1]%p); z[s]=0
            I-=z*I[s]
            T-=z*T[s]
        Q=(I%p@Q)%p
        changed=np.nonzero(perm!=np.arange(m-r))[0]
        M[r+changed,j:]=M[r+perm[changed],j:]
        M[:,j:] -= M[:,[j+l for l in labels]] @ Q
        # Keep all prior inactive coordinates zero on current pivot rows, free entries are already determined.
        M[:,j:] -= np.floor(M[:,j:]/p)*p
        M[r:r+h,j:]=Q
        r+=h
    if not ker:return len(piv)
    free=np.setdiff1d(np.arange(n),np.array(piv,dtype=int))
    B=np.zeros((n,len(free)))
    B[free]=np.eye(len(free)); B[piv]=(-M[:r,free])%p
    K=M[r:,n:].copy()
    assert not np.any((A@B)%p) and not np.any((K@A)%p)
    return K,B

from math import gcd

def one_block(a,b,c,r,seed=1,sparse=True,profile=None):
    L=a+b-2; E=a*b-r; n=r//c; hi=r%n if False else r-n*c; lo=c-hi
    batches=gcd(lo,hi) if lo and hi else max(lo,hi)
    hh0,ll0=(hi//batches,lo//batches) if profile is None else profile
    sizes=[n+1]*hh0+[n]*ll0
    k=sum(sizes)
    rng=np.random.Generator(np.random.PCG64(seed))
    def rand(m,n):return rng.integers(0,p,(m,n),dtype=np.int64).astype(np.float64)
    X=rand(k,a);Y=rand(k,b);Z=rand(k,len(sizes))
    X[:,0]=Y[:,0]=1
    if sparse or k==r:
        free=np.sort(rng.choice(a*b,a*b-r+k,replace=False)) if k<r else np.arange(a*b)
        A=(X[:,:,None]*Y[:,None,:]).reshape(k,a*b)[:,free]%p
        _,W0=reduce(A)
        if W0.shape[1]!=E: return (-1,0,0,batches)
        W=np.zeros((a*b,E))
        W[free,:]=W0
    else:
        XX=rand(r-k,a); YY=rand(r-k,b); XX[:,0]=YY[:,0]=1
        A=np.vstack([(X[:,:,None]*Y[:,None,:]).reshape(k,a*b),(XX[:,:,None]*YY[:,None,:]).reshape(r-k,a*b)])%p
        _,W=reduce(A)
        if W.shape[1]!=E:return (-1,0,0,batches)
    del A
    W=W.reshape(a,b,E)
    R0=Y@W.transpose(1,0,2)[:,1:,:].reshape(b,-1)
    R1=X@W[:,1:,:].reshape(a,-1)
    M=np.hstack((R0,R1)).reshape(k,L,E)%p
    del R0,R1,W
    K=[];B=[];groups=np.split(np.arange(k),np.cumsum(sizes)[:-1])
    for g in groups:
        lft,rgt=reduce(M[g].reshape(-1,E))
        expected=min(E,len(g)*(L-len(g)+1))
        if rgt.shape!=(E,E-expected) or lft.shape!=(len(g)*L-expected,len(g)*L): return (-1,0,0,batches)
        K.append(lft);B.append(rgt)
    ds=sum(T.shape[1] for T in B); hh=sum(T.shape[0] for T in K)
    assert hh-ds==k*L-len(sizes)*E and max(hh,ds)<=20000
    if not ds:return ds,hh,0,batches
    out=[]
    for i,g in enumerate(groups):
        C=np.stack([K[i][:,l*L:(l+1)*L]@M[u] for l,u in enumerate(g)])%p
        H=K[i].shape[0]; bl=[]
        for j,F in enumerate(B):
            if not F.shape[1]:continue
            if i==j:bl.append(np.zeros((H,F.shape[1])));continue
            Mij=(Z[g,j]@C.reshape(len(g),-1)).reshape(H,E)%p
            bl.append(Mij@F)
        out.append(np.hstack(bl)%p)
    return ds,hh,reduce(np.vstack(out),False),batches
def run(c):
    for use_sparse in (True,False):
        for seed in (1,2,3):
            N,H,R,d=one_block(*c,seed=seed,sparse=use_sparse)
            if N>=0 and R==N:
                return [*c,N,H,R,d,seed,use_sparse]
    return [*c,N,H,R,d,seed,use_sparse]
import multiprocessing as mp
def batch(cases,workers=2):
    with mp.Pool(workers) as pool:
        for ans in pool.imap_unordered(run,sorted(cases,key=lambda x:-x[0]*x[1]*x[2])):
            print(*ans,flush=True)
            assert ans[4]>=0 and ans[4]==ans[6]
def checkpoints(a):
    out=[]
    for s in range(1,a-2):
        D=a+s-2
        delta=a-s-2
        upper=(a*D*delta-D+1)//2+3
        def budget(b):
            c=b+s
            den=a+b+c-2
            return (a*b*c+den-1)//den
        for b in range(3*a+1,upper+1):
            r=budget(b)
            diff=r-budget(b-2)
            assert diff<=a
            if diff<a:
                out.append([a,b,b+s,r])
    return out



from functools import lru_cache

def split_profiles(A,B,w1,w0,n):
    @lru_cache(None)
    def best(a,b):
        if min(a,b)<0 or a*w1-b*w0<0:return None
        if not a and not b:return (0,0,())
        out=(a*(n+1)+b*n,1,((a,b),))
        for i in range(1 if a else 0,a+1):
            for j in range(b+1):
                if (i,j)==(0,0) or (i,j)==(a,b) or i*w1<j*w0:continue
                v=best(a-i,b-j)
                if v is None: continue
                key=(max(v[0], i*(n+1)+j*n),v[1]+1,((i,j),)+v[2])
                if key<out:out=key
        return out
    return best(A,B)[2]

def check(ca):
    a,b,c,r=ca;L=a+b-2;E=a*b-r;n,hi=divmod(r,c);lo=c-hi
    d=gcd(lo,hi); w1=(n+1)*L-E;w0=E-n*L
    primitive=split_profiles(hi,lo,w1,w0,n)
    profiles=[[((hi//g,lo//g),g)] for g in range(d,0,-1) if d%g==0]
    if len(primitive)>1:
        from collections import Counter
        o=list(Counter(primitive).items())
        if o not in profiles: profiles.insert(0,o)
    checked=[]
    for trial in profiles:
        oks=[]
        for shape,mult in trial:
            ans=None
            for sparse in (True,False):
                if not sparse and shape[0]+shape[1]>c//3 and len(trial)>1:continue
                for seed in (1,2,3,4):
                    N,H,R,_=one_block(*ca,seed=seed,sparse=sparse,profile=shape)
                    if N>=0 and R==N:
                        ans=dict(shape=shape,mult=mult,N=N,H=H,R=R,seed=seed,sparse=sparse);break
                    checked.append((shape,mult,N,H,R,seed,sparse))
                if ans:break
            if not ans:break
            oks.append(ans)
        if len(oks)==len(trial):return dict(case=ca,ok=True,blocks=oks,full=a*b*c)
    return dict(case=ca,ok=False,checked=checked)

def need(ca):
    a,b,c,r=ca;L=a+b-2;E=a*b-r
    t=max(t for t in range(1,a+1) if t*(L-t+1)<=E)
    return E>t*L


LOCKED=json.loads(r'''[{"case":[11,37,44,199],"ok":true,"blocks":[{"shape":[11,10],"mult":1,"N":360,"H":362,"R":360,"seed":1,"sparse":true},{"shape":[12,11],"mult":1,"N":396,"H":396,"R":396,"seed":1,"sparse":true}],"full":17908},{"case":[11,69,70,359],"ok":true,"blocks":[{"shape":[9,61],"mult":1,"N":1830,"H":1832,"R":1830,"seed":1,"sparse":true}],"full":53130},{"case":[11,80,82,422],"ok":true,"blocks":[{"shape":[6,35],"mult":2,"N":1155,"H":1156,"R":1155,"seed":1,"sparse":false}],"full":72160},{"case":[11,93,96,496],"ok":true,"blocks":[{"shape":[1,5],"mult":16,"N":185,"H":185,"R":185,"seed":1,"sparse":false}],"full":98208},{"case":[11,106,107,562],"ok":true,"blocks":[{"shape":[27,80],"mult":1,"N":3920,"H":3922,"R":3920,"seed":1,"sparse":true}],"full":124762},{"case":[11,114,118,614],"ok":true,"blocks":[{"shape":[12,47],"mult":2,"N":2115,"H":2116,"R":2115,"seed":1,"sparse":false}],"full":147972},{"case":[11,137,139,735],"ok":true,"blocks":[{"shape":[40,99],"mult":1,"N":6138,"H":6140,"R":6138,"seed":1,"sparse":true}],"full":209473},{"case":[11,147,152,798],"ok":true,"blocks":[{"shape":[1,3],"mult":38,"N":177,"H":177,"R":177,"seed":1,"sparse":false}],"full":245784},{"case":[11,192,195,1040],"ok":true,"blocks":[{"shape":[1,2],"mult":65,"N":174,"H":174,"R":174,"seed":1,"sparse":false}],"full":411840},{"case":[11,215,216,1161],"ok":true,"blocks":[{"shape":[3,5],"mult":27,"N":520,"H":520,"R":520,"seed":1,"sparse":false}],"full":510840},{"case":[11,240,246,1312],"ok":true,"blocks":[{"shape":[1,2],"mult":82,"N":206,"H":206,"R":206,"seed":1,"sparse":false}],"full":649440},{"case":[11,351,355,1917],"ok":true,"blocks":[{"shape":[2,3],"mult":71,"N":492,"H":492,"R":492,"seed":1,"sparse":false}],"full":1370655},{"case":[11,418,420,2280],"ok":true,"blocks":[{"shape":[3,4],"mult":60,"N":812,"H":812,"R":812,"seed":1,"sparse":false}],"full":1931160},{"case":[12,39,42,216],"ok":true,"blocks":[{"shape":[1,6],"mult":6,"N":162,"H":162,"R":162,"seed":1,"sparse":false}],"full":19656},{"case":[12,40,43,222],"ok":true,"blocks":[{"shape":[3,15],"mult":1,"N":420,"H":426,"R":420,"seed":1,"sparse":true},{"shape":[4,21],"mult":1,"N":588,"H":588,"R":588,"seed":1,"sparse":true}],"full":20640},{"case":[12,41,47,236],"ok":true,"blocks":[{"shape":[1,46],"mult":1,"N":966,"H":970,"R":966,"seed":1,"sparse":true}],"full":23124},{"case":[12,42,44,231],"ok":true,"blocks":[{"shape":[1,3],"mult":11,"N":99,"H":99,"R":99,"seed":1,"sparse":false}],"full":22176},{"case":[12,43,45,237],"ok":true,"blocks":[{"shape":[4,11],"mult":3,"N":374,"H":376,"R":374,"seed":1,"sparse":false}],"full":23220},{"case":[12,44,45,240],"ok":true,"blocks":[{"shape":[1,2],"mult":15,"N":76,"H":76,"R":76,"seed":1,"sparse":false}],"full":23760},{"case":[12,45,46,246],"ok":true,"blocks":[{"shape":[8,15],"mult":2,"N":585,"H":588,"R":585,"seed":1,"sparse":true}],"full":24840},{"case":[12,46,54,271],"ok":true,"blocks":[{"shape":[1,53],"mult":1,"N":1113,"H":1115,"R":1113,"seed":1,"sparse":true}],"full":29808},{"case":[12,49,54,281],"ok":true,"blocks":[{"shape":[11,43],"mult":1,"N":1376,"H":1377,"R":1376,"seed":1,"sparse":true}],"full":31752},{"case":[12,50,55,287],"ok":true,"blocks":[{"shape":[12,43],"mult":1,"N":1419,"H":1424,"R":1419,"seed":1,"sparse":true}],"full":33000},{"case":[12,56,60,320],"ok":true,"blocks":[{"shape":[1,2],"mult":20,"N":84,"H":84,"R":84,"seed":1,"sparse":false}],"full":40320},{"case":[12,57,61,326],"ok":true,"blocks":[{"shape":[10,19],"mult":1,"N":817,"H":820,"R":817,"seed":1,"sparse":true},{"shape":[11,21],"mult":1,"N":903,"H":904,"R":903,"seed":2,"sparse":true}],"full":41724},{"case":[12,62,65,353],"ok":true,"blocks":[{"shape":[28,37],"mult":1,"N":1887,"H":1888,"R":1887,"seed":1,"sparse":true}],"full":48360},{"case":[12,63,66,359],"ok":true,"blocks":[{"shape":[29,37],"mult":1,"N":1924,"H":1929,"R":1924,"seed":1,"sparse":true}],"full":49896},{"case":[12,66,68,374],"ok":true,"blocks":[{"shape":[2,2],"mult":17,"N":116,"H":116,"R":116,"seed":1,"sparse":false}],"full":53856},{"case":[12,67,69,380],"ok":true,"blocks":[{"shape":[35,34],"mult":1,"N":2006,"H":2010,"R":2006,"seed":1,"sparse":true}],"full":55476},{"case":[12,68,75,400],"ok":true,"blocks":[{"shape":[1,2],"mult":25,"N":92,"H":92,"R":92,"seed":1,"sparse":false}],"full":61200},{"case":[12,69,70,389],"ok":true,"blocks":[{"shape":[39,31],"mult":1,"N":1984,"H":1985,"R":1984,"seed":1,"sparse":true}],"full":57960},{"case":[12,69,76,406],"ok":true,"blocks":[{"shape":[13,25],"mult":2,"N":1175,"H":1176,"R":1175,"seed":1,"sparse":true}],"full":62928},{"case":[12,70,71,395],"ok":true,"blocks":[{"shape":[4,3],"mult":1,"N":195,"H":200,"R":195,"seed":1,"sparse":false},{"shape":[9,7],"mult":4,"N":455,"H":455,"R":455,"seed":1,"sparse":false}],"full":59640},{"case":[12,88,94,517],"ok":true,"blocks":[{"shape":[47,47],"mult":1,"N":3243,"H":3243,"R":3243,"seed":1,"sparse":true}],"full":99264},{"case":[12,89,95,523],"ok":true,"blocks":[{"shape":[48,47],"mult":1,"N":3290,"H":3292,"R":3290,"seed":1,"sparse":true}],"full":101460},{"case":[12,105,110,616],"ok":true,"blocks":[{"shape":[3,2],"mult":22,"N":178,"H":178,"R":178,"seed":1,"sparse":false}],"full":138600},{"case":[12,106,111,622],"ok":true,"blocks":[{"shape":[67,44],"mult":1,"N":3960,"H":3962,"R":3960,"seed":1,"sparse":true}],"full":141192},{"case":[12,119,123,697],"ok":true,"blocks":[{"shape":[82,41],"mult":1,"N":4346,"H":4346,"R":4346,"seed":1,"sparse":true}],"full":175644},{"case":[12,120,124,703],"ok":true,"blocks":[{"shape":[83,41],"mult":1,"N":4387,"H":4389,"R":4387,"seed":1,"sparse":true}],"full":178560},{"case":[12,130,133,760],"ok":true,"blocks":[{"shape":[5,2],"mult":19,"N":240,"H":240,"R":240,"seed":1,"sparse":false}],"full":207480},{"case":[12,131,134,766],"ok":true,"blocks":[{"shape":[48,19],"mult":2,"N":2299,"H":2300,"R":2299,"seed":1,"sparse":false}],"full":210648},{"case":[12,138,140,805],"ok":true,"blocks":[{"shape":[15,5],"mult":7,"N":655,"H":655,"R":655,"seed":1,"sparse":false}],"full":231840},{"case":[12,139,141,811],"ok":true,"blocks":[{"shape":[116,23],"mult":1,"N":3938,"H":3940,"R":3938,"seed":1,"sparse":true}],"full":235188,"oriented":[12,141,139,811]},{"case":[12,143,144,832],"ok":true,"blocks":[{"shape":[7,2],"mult":16,"N":278,"H":278,"R":278,"seed":1,"sparse":false}],"full":247104},{"case":[12,144,145,838],"ok":true,"blocks":[{"shape":[113,32],"mult":1,"N":4480,"H":4482,"R":4480,"seed":1,"sparse":true}],"full":250560}]''')

def locked_one(meta):
    ca=meta["case"]
    args=meta.get("oriented",ca)
    out=[]
    for cert in meta["blocks"]:
        N,H,R,_=one_block(*args,seed=cert["seed"],sparse=cert["sparse"],profile=cert["shape"])
        assert [N,H,R]==[cert["N"],cert["H"],cert["R"]]
        assert N>=0 and R==N
        out.append([*cert["shape"],cert["mult"],N,H,R,cert["seed"],cert["sparse"]])
    print(json.dumps(dict(case=ca,oriented=args,blocks=out,full=meta["full"])),flush=True)
    return tuple(ca)

def main():
    axes=[int(x) for x in sys.argv[1:]] or [11,12]
    assert set(axes)<={11,12}
    allrows=[ca for a in axes for ca in checkpoints(a)]
    assert all(4<=a<=b<c<min(a+b-2,(a-1)*(b-1)) for a,b,c,r in allrows)
    todos={tuple(ca) for ca in allrows if need(ca)}
    selected=[c for c in LOCKED if c["case"][0] in axes]
    assert len({tuple(o["case"]) for o in selected})==len(selected)
    assert {tuple(o["case"]) for o in selected}==todos,"selection has an unverified checkpoint"
    for o in selected:
       a,b,c,r=o["case"]; aa,bb,cc,rr=o.get("oriented",o["case"])
       assert aa==a and sorted((bb,cc))==sorted((b,c)) and rr==r
       L=aa+bb-2;E=aa*bb-rr; n,hi=divmod(rr,cc);lo=cc-hi
       assert sum(k["shape"][0]*k["mult"] for k in o["blocks"])==hi
       assert sum(k["shape"][1]*k["mult"] for k in o["blocks"])==lo
       for k in o["blocks"]:
           h,l=k["shape"]
           assert k["H"]-k["N"]==(h*(n+1)+l*n)*L-(h+l)*E
       assert o["full"]==a*b*c
    print("axes/count/negative/exact",axes,len(allrows),len(todos),len(selected),flush=True)
    if os.environ.get("ARITHMETIC_ONLY")=="1":return
    with mp.Pool(2) as pool:
        assert set(pool.imap_unordered(locked_one,selected))==todos

if __name__=="__main__":main()
