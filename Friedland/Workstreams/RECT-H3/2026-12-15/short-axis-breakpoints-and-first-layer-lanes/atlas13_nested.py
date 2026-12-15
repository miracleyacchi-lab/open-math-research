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
def partitions(c,r,E,L):
    n=r//c; h=r-n*c; l=c-h; q=L-(E-n*L); Y=E-n*L
    if h<=0 or l<=0 or min(q,Y)<=0:return [[list(range(c))]],0
    greedy=[]
    for x in range(1,min(h,10)+1):
        hs=[x]*(h//x)+([h%x] if h%x else [])
        ls=[v*q//Y for v in hs]
        extra=l-sum(ls)
        if extra<0 or extra>len(ls):continue
        for i in sorted(range(len(ls)),key=lambda i:hs[i]*q%Y,reverse=True)[:extra]:
            ls[i]+=1
        res=sum(max(0, y*Y-x*q) for x,y in zip(hs,ls))
        scale=max(x+y for x,y in zip(hs,ls))
        greedy.append((scale**3*len(hs)+res**3/10, list(zip(hs,ls))))
    return sorted(greedy)
class Setup:
    def __init__(self,a,b,c,r,seed=1):
        L=a+b-2; E=a*b-r; n=r//c; h=r-n*c; l=c-h
        self.n=n;self.h=h;self.l=l;self.c=c;self.E=E;self.L=L
        rng=np.random.Generator(np.random.PCG64(seed))
        def rand(m,n):return rng.integers(0,p,(m,n),dtype=np.int64).astype(np.float64)
        self.rand=rand
        X=rand(r,a); Y=rand(r,b); X[:,0]=Y[:,0]=1
        _,W=reduce((X[:,:,None]*Y[:,None,:]).reshape(r,a*b)%p)
        assert W.shape[1]==E
        W=W.reshape(a,b,E)
        self.WF=np.ascontiguousarray(W.transpose(1,0,2)[:,1:,:].reshape(b,-1))
        self.WS=np.ascontiguousarray(W[:,1:,:].reshape(a,-1))
        del W
        self.X=X;self.Y=Y
        self.gp=np.array_split(np.arange(r),c)
        assert list(map(len,self.gp))==[n+1]*h+[n]*l
        self.K=[];self.B=[]
        for g in self.gp:
            k,bs=reduce(self.jmat(g).reshape(-1,E))
            self.K.append(k);self.B.append(bs)
            assert bs.shape[1]==E-min(E,len(g)*(L-len(g)+1))
        assert sum(z.shape[0] for z in self.K)-sum(z.shape[1] for z in self.B)==r*L-c*E
    def jmat(self,g):
        R0=self.Y[g]@self.WF; R1=self.X[g]@self.WS
        return np.hstack((R0,R1)).reshape(len(g),self.L,self.E)%p
    def response(self,gets,gives):
        out=[]; nr=sum(self.K[i].shape[0] for i in gets); nc=sum(self.B[j].shape[1] for j in gives)
        if not min(nr,nc):return np.zeros((nr,nc))
        for gi in gets:
            g=self.gp[gi];M=self.jmat(g)
            H=self.K[gi].shape[0]
            C=np.stack([self.K[gi][:,l*self.L:(l+1)*self.L]@M[l] for l in range(len(g))])%p
            Z=self.rand(len(g),len(gives))
            bl=[]
            for jj,gj in enumerate(gives):
                F=self.B[gj]
                if not F.shape[1]:continue
                if gi==gj:bl.append(np.zeros((H,F.shape[1])));continue
                Mij=(Z[:,jj]@C.reshape(len(g),-1)).reshape(H,self.E)%p
                bl.append(Mij@F)
            out.append(np.hstack(bl)%p)
        return np.vstack(out)
    def inner(self,prof):
        groups=[]
        hi,lo=0,self.h
        for x,y in prof:
            groups.append(list(range(hi,hi+x))+list(range(lo,lo+y)))
            hi+=x;lo+=y
        assert hi==self.h and lo==self.c
        kr=[];cl=[]
        for group in groups:
            kk,bb=reduce(self.response(group,group))
            kr.append(bb);cl.append(kk)
        ds=sum(F.shape[1] for F in kr); hh=sum(C.shape[0] for C in cl)
        if ds>hh:return ds,hh,-1,[(xx.shape[1],yy.shape[0]) for xx,yy in zip(kr,cl)]
        if not ds:return ds,hh,0,[(xx.shape[1],yy.shape[0]) for xx,yy in zip(kr,cl)]
        ls=[[i,K] for i,K in enumerate(cl) if K.shape[0]]
        rs=[[j,B] for j,B in enumerate(kr) if B.shape[1]]
        rect=[]
        for i,K in ls:
            row=[]
            for j,B in rs:
                row.append(np.zeros((K.shape[0],B.shape[1])) if i==j else K@self.response(groups[i],groups[j])@B%p)
            rect.append(np.hstack(row))
        rank=reduce(np.vstack(rect),False)
        return ds,hh,rank,[(xx.shape[1],yy.shape[0]) for xx,yy in zip(kr,cl)]
def one_staged(a,b,c,r,seed=1):
    P=partitions(c,r,a*b-r,a+b-2)
    S=Setup(a,b,c,r,seed=seed)
    for score,prof in P:
        N,H,R,s=S.inner(prof)
        if N==R:return [a,b,c,r,prof,N,H,R,seed]
    return [a,b,c,r,prof,N,H,R,seed]
if __name__=="__main__":
    cases=json.loads(sys.argv[1]) if len(sys.argv)>1 else [(13,176,179,1119),(13,177,183,1135),(13,146,148,921),(13,115,118,723),(13,149,154,950)]
    for c in cases:
        ans=one_staged(*c)
        print(ans,flush=True)
