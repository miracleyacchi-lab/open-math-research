import os
os.environ["OPENBLAS_NUM_THREADS"]="3"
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
P=1009
def kernel(A, bs=24):
    A=np.ascontiguousarray(np.asarray(A,dtype=np.int64)%P,dtype=np.float64)
    nr,nc=A.shape
    assert max(nr,nc)*(P-1)**2 < 2**53
    rank=0; piv=[]
    for lo in range(0,nc,bs):
        if rank==nr: break
        hi=min(nc,lo+bs); r0=rank
        M=np.zeros((nr-r0,hi-lo),dtype=np.float64)
        for j in range(lo,hi):
            I=np.flatnonzero(A[rank:,j])
            if not len(I): continue
            i=int(I[0]+rank); k=rank-r0
            if i!=rank:
                A[[i,rank]]=A[[rank,i]]
                M[[i-r0,k]]=M[[k,i-r0]]
            v=pow(int(A[rank,j]),-1,P)
            if hi<nc:
                row=A[rank,hi:].astype(np.int64)
                if k: row-=(M[k,:k]@A[r0:rank,hi:]).astype(np.int64)
                A[rank,hi:]=((row%P)*v)%P
            A[rank,j:hi]=(A[rank,j:hi].astype(np.int64)*v)%P
            if rank+1<nr:
                inp=A[rank+1:,j].copy()
                M[k+1:,k]=inp
                A[rank+1:,j:hi]=(A[rank+1:,j:hi]-inp[:,None]*A[rank,j:hi]).astype(np.int64)%P
            piv.append(j); rank+=1
            if rank==nr: break
        k=rank-r0
        if k and rank<nr and hi<nc:
            A[rank:,hi:]=(A[rank:,hi:]-M[k:,:k]@A[r0:rank,hi:]).astype(np.int64)%P
    free=[j for j in range(nc) if j not in set(piv)]
    X=np.zeros((nc,len(free)),dtype=np.float64)
    X[free]=np.eye(len(free))
    if free:
        for i in range(rank-1,-1,-1):
            p=piv[i]
            X[p]=(-(A[i,p+1:]@X[p+1:]).astype(np.int64))%P
    return X.astype(np.int64)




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
        W=kernel((X[:,:,None]*Y[:,None,:]).reshape(r,a*b)%p).astype(np.float64)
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
            M=self.jmat(g).reshape(-1,E)
            expected=min(E,len(g)*(L-len(g)+1))
            if expected==E:
                bs=np.zeros((E,0)); k=kernel(M.T).T.astype(np.float64)
                assert not np.any((k@M)%p)
            else:
                bs=kernel(M).astype(np.float64); assert not np.any((M@bs)%p)
                k=np.zeros((len(g)*(len(g)-1),len(g)*L)); left=0
                for i,g1 in enumerate(g):
                    for j,g2 in enumerate(g):
                        if i==j:continue
                        k[left,i*L:i*L+a-1]=(X[g2,1:]-X[g1,1:])%p
                        k[left,j*L+a-1:(j+1)*L]=(Y[g2,1:]-Y[g1,1:])%p
                        left+=1
                assert not np.any((k@M)%p)
                assert reduce(k,ker=False)==len(k)
            self.K.append(k);self.B.append(bs)
            assert bs.shape[1]==E-expected and k.shape[0]==len(g)*L-expected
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


def ordinary_first_jet(a,b,c,r,seed=1):
    L=a+b-2
    rng=np.random.Generator(np.random.PCG64(seed))
    def rand(m,n):return rng.integers(0,p,(m,n),dtype=np.int64).astype(np.float64)
    X=rand(r,a);Y=rand(r,b);Z=rand(r,c)
    X[:,0]=Y[:,0]=1
    rad=(X[:,:,None]*Y[:,None,:]).reshape(r,a*b)%p
    _,W=reduce(rad)
    if W.shape[1]!=a*b-r:return -1,0,0
    E=W.shape[1]
    W=W.reshape(a,b,E)
    R0=Y@W.transpose(1,0,2)[:,1:,:].reshape(b,-1)
    R1=X@W[:,1:,:].reshape(a,-1)
    M=np.hstack((R0,R1)).reshape(r,L,E)%p
    K=[];B=[];groups=np.array_split(np.arange(r),c)
    for g in groups:
        lft,rgt=reduce(M[g].reshape(-1,E))
        K.append(lft); B.append(rgt)
    ds=sum(T.shape[1] for T in B)
    hh=sum(T.shape[0] for T in K)
    assert hh-ds==r*L-c*E
    assert max(hh,ds)<=20000
    # For each label precompute K_{i,label} M_label.
    out=[]
    for i,g in enumerate(groups):
        C=np.stack([K[i][:,l*L:(l+1)*L]@M[u] for l,u in enumerate(g)])%p
        H=K[i].shape[0]
        blocks=[]
        for j,F in enumerate(B):
            if not F.shape[1]:continue
            if i==j:blocks.append(np.zeros((H,F.shape[1])));continue
            Mij=(Z[g,j]@C.reshape(len(g),-1)).reshape(H,E)%p
            blocks.append(Mij@F)
        out.append(np.hstack(blocks)%p)
    return ds,hh,reduce(np.vstack(out),False)



def exact_budget(a,b,c):
    L=a+b-2
    return (a*b*c+L+c-1)//(L+c)

def half_integral_cuts(a,b,c):
    r=exact_budget(a,b,c)
    T,v=13,2
    assert 2*r==T*c and T==a-1 and c%v==0
    M=[r//a+(h<r%a) for h in range(a)]
    K=[b-x for x in M]
    assert min(K)>=T-1
    s=0; min_margin=None
    for j in range(c//v):
        active=[(j*T+i)%a for i in range(T)]
        aset=set(active)
        D=[(v-(g in aset))*K[g]-(T-(g in aset)) for g in range(a)]
        assert min(D)>=0
        for mask in range(1<<T):
            H={h for i,h in enumerate(active) if mask>>i&1}
            lhs=sum(max(0,D[g]-(len(H)-(g in H))*(K[g]-1)) for g in range(a))
            rhs=sum(M[h]-1 for h in aset-H)
            margin=rhs-lhs
            assert margin>=0,(j,mask,margin)
            min_margin=margin if min_margin is None else min(min_margin,margin)
            s+=1
    print("half integral",a,b,c,r,"actual-width-2 flow cuts",s,"blocks",c//2,"min-slack",min_margin,flush=True)

if __name__=="__main__":
    from fractions import Fraction
    from math import ceil
    bp=[]
    for b in range(43,133):
        rb=ceil(7*b-14+Fraction(140,b+10))
        if rb-ceil(7*(b-2)-14+Fraction(140,b+8))<14:
            bp.append((b,b+8,rb))
    assert bp==[(60,68,408),(61,69,415),(130,138,897),(131,139,904)]
    for b,c,r in bp: assert exact_budget(14,b,c)==r
    assert 14*60-408==6*(14+60-2)
    assert 6*(14+60-2-5) <= 14*60-408 < 7*(14+60-2-6)
    print("exact parity checkpoints",bp,flush=True)
    ans=ordinary_first_jet(14,61,69,415,seed=1)
    assert ans==(2108,2112,2108),ans
    print("ordinary first-jet",14,61,69,415,*ans,1,flush=True)
    half_integral_cuts(14,130,138)
    if "--skip-nested" not in sys.argv:
        X=Setup(14,131,139,904,seed=1)
        d0,h0,rank,profile=X.inner([(2,2)]*34+[(2,1)])
        assert (d0,h0,rank)==(70,72,70),(d0,h0,rank)
        assert sorted(profile)==[(0,70)]+[(2,0)]*33+[(4,2)]
        print("nested literal jet",14,131,139,904,d0,h0,rank,"seed 1",flush=True)
