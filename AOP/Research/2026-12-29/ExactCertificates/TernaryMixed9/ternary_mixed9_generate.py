#!/usr/bin/env python3
import json,sys,itertools,numpy as np,time
p=7
D=25
HC=np.array([[1,0,0],[0,1,0],[0,1,1],[0,1,2],[1,0,1],[1,0,2],[1,1,1],[1,1,2],[1,2,1],[1,2,2]],dtype=np.int64).T
LC=np.array([[2,0,0],[0,2,0],[0,1,1],[0,1,2],[1,0,1],[1,0,2],[2,2,2],[2,2,1],[2,1,2],[2,1,1]],dtype=np.int64).T
h=np.array([0,0,1],dtype=np.int64)
dims=[9]+[3]*8
def require(b,msg):
    if not b: raise ValueError(msg)
def features(C):
    V={tuple((C[:,:2]@t)%3) for t in itertools.product(range(3),repeat=2)}
    V |= {tuple((c*C[:,i])%3) for i in range(2,10) for c in (1,2)}
    return V
def setup():
    require(np.array_equal((HC@LC.T)%3,np.zeros((3,3),dtype=np.int64)),"not orthogonal")
    V=set(itertools.product(range(3),repeat=3))-{(0,0,1),(0,0,2)}
    require(features(HC)==V and features(LC)==V,"feature maps not bijective")
    require(np.array_equal(LC,(HC*np.array([2,2,1,1,1,1,2,2,2,2]))%3),"not involutive diagonal")
    B=HC[:,:3]
    free=list(range(3,10))
    lookup={tuple((B@v)%3):v for v in itertools.product(range(3),repeat=3)}
    require(len(lookup)==27,"bad pivot")
    inv=np.array([lookup[t] for t in ((1,0,0),(0,1,0),(0,0,1))],dtype=np.int64).T
    X=(np.arange(3**7)[:,None]//(3**np.arange(6,-1,-1)))%3
    lat=(X@LC[:,free].T)%3
    E=np.where((lat[:,0]==0)&(lat[:,1]==0)&(lat[:,2]!=0))[0]
    count=(lat==0).all(axis=1).sum()
    require(len(E)==162 and count==81,"bad fibers")
    A=[]
    for s in (h,2*h):
        x=np.zeros((len(X),10),dtype=np.int64)
        x[:,free]=X; x[:,:3]=((s-X@HC[:,free].T)@inv.T)%3
        require(np.all((x@HC.T)%3==s),"bad syndrome")
        A.append(np.concatenate(((3*x[:,0]+x[:,1])[:,None],x[:,2:]),axis=1))
    return A,E
def fft(X):
    y=X.reshape((3,)*7+(D,))
    for i in range(7):
        a,b,c=np.moveaxis(y,i,0)
        y=np.moveaxis(np.stack(((a+b+c)%p,(a+2*b+4*c)%p,(a+4*b+2*c)%p)),0,i)
    return y.reshape((-1,D))
def project(point,A,E):
    out=[]
    for x in A:
        f=np.stack([np.array(t)[x[:,j]] for j,t in enumerate(point)],axis=1)
        w=np.prod(f,axis=1)%p
        col=[w]
        for i,d in enumerate(dims):
            rest=np.prod(np.delete(f,i,axis=1),axis=1)%p
            col += [rest*(x[:,i]==k) for k in range(1,d)]
        vals=np.stack(col,axis=1).astype(np.int16)
        out.append(fft(vals)[E])
    return np.concatenate(out)
def check_direct(point,A,E,Q):
    exponents=(np.arange(3**7)[:,None]//(3**np.arange(6,-1,-1)))%3
    cols=[None]+[(i,k) for i,d in enumerate(dims) for k in range(1,d)]
    for a,Y in enumerate(A):
        for rr,j in ((0,0),(55,8),(161,24)):
            freq=(E[rr]//(3**np.arange(6,-1,-1)))%3
            coeff=np.array([1,2,4])[(exponents@freq)%3]
            f=np.stack([np.array(t)[Y[:,i]] for i,t in enumerate(point)],axis=1)
            if cols[j]:
                i,k=cols[j]; f[:,i]=(Y[:,i]==k)
            direct=np.sum(coeff*(np.prod(f,axis=1)%7))%7
            require(direct==Q[162*a+rr,j],"FFT direct disagreement")
def matrix(points,checks=True):
    A,E=setup()
    results=[]
    for i,t in enumerate(points):
        require([len(x) for x in t]==dims and all(x[0]==1 and all(type(v)==int and 0<v<p for v in x) for x in t),"physical coordinates invalid")
        Q=project(t,A,E)
        if checks and i in (0,len(points)-1): check_direct(t,A,E,Q)
        results.append(Q)
    return np.concatenate(results,axis=1)
def discover(Q):
    X=Q.astype(np.int16).copy()
    rows=list(range(len(Q))); cols=[]; piv=[]
    r=0
    for j in range(Q.shape[1]):
        candidates=np.flatnonzero(X[r:,j])
        if not len(candidates): continue
        k=r+int(candidates[0]); X[[r,k]]=X[[k,r]]; rows[r],rows[k]=rows[k],rows[r]
        u=int(X[r,j]); piv.append(u); cols.append(j)
        X[r,j:]=X[r,j:]*pow(u,-1,p)%p
        X[r+1:,j:]=(X[r+1:,j:]-X[r+1:,j,None]*X[r,j:])%p
        r+=1
        if r==len(Q):break
    return rows[:r],cols,piv
def verify(cert):
    require(len(cert["points"])==13,"expected 13 literal points")
    Q=matrix(cert["points"])
    rr,cc,pp=cert["rows"],cert["columns"],cert["pivots"]
    require(len(rr)==len(cc)==len(pp)==324 and sorted(rr)==list(range(324)) and len(set(cc))==324 and cc[:300]==list(range(300)) and all(0<=u<325 for u in cc),"invalid exact minor")
    X=Q[np.ix_(rr,cc)].astype(np.int16).copy()
    d=[1]
    for j,u in enumerate(pp):
        require(type(u)==int and 0<u<p and X[j,j]==u,"incorrect fixed pivot")
        d.append(d[-1]*u%p)
        X[j,j:]=X[j,j:]*pow(u,-1,p)%p
        X[j+1:,j:]=(X[j+1:,j:]-X[j+1:,j,None]*X[j,j:])%p
    require(d[300]==cert["floorDet"] and d[324]==cert["ceilingDet"] and d[300] and d[324],"invalid determinant residues")
    print("PASS physical mixed format dimensions=(9,3^8), D=25, N=59049, baseline s=2349, rank=58725; 324×325 quotient")
    print("floor: s=2361, affine rank=59025, exact 300-minor det="+str(d[300])+" mod 7")
    print("ceiling: s=2362, affine rank=59049, exact 324-minor det="+str(d[324])+" mod 7")
if __name__=="__main__":
    if len(sys.argv)==2:
        with open(sys.argv[1]) as f: verify(json.load(f))
    else:
        rg=np.random.default_rng(89127)
        P=[[[1]+rg.integers(1,p,d-1).tolist() for d in dims] for k in range(13)]
        Q=matrix(P); rr,cc,pp=discover(Q)
        print("RANK",len(rr), sum(u<300 for u in cc),file=sys.stderr)
        ds=[1]
        for u in pp:ds.append(ds[-1]*u%p)
        if len(rr)==324 and cc[:300]==list(range(300)):
            cert={"points":P,"rows":rr,"columns":cc,"pivots":pp,"floorDet":ds[300],"ceilingDet":ds[324]}
            print(json.dumps(cert,separators=(",",":")))
            verify(cert)
