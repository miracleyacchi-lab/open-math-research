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
def gate(a,b,c):
    s=a//2;L=a+b-2
    assert a==2*s>=6 and a<=b<c<L
    r=(a*b*c+L+c-1)//(L+c)
    m,t=divmod(r,s)
    good=2*r+m*(b+c-2)>=2*b*c
    assert good==(r*(L+c)-a*b*c>=t*(b+c-2))
    if good:
        assert r>b+c
        for M in [m,m+int(t!=0)]:
            assert 2<=M<=b
            U=2*b*c-M*(b+c)
            assert U<=2*(r-M)
            assert U-2*((b-M+1)*(c-M+1)-1)==(M-2)*(b+c-2*M)>=0
        return r
def test(a,b,c,M,r):
    N=r-M
    rng=np.random.Generator(np.random.PCG64(1))
    def rnd(n):return rng.integers(0,p,(N,n)).astype(np.float64)
    Y,Z=rnd(b),rnd(c)
    cols=[]
    for i in range(b):
        for j in range(c):
            if i<M and j<M:continue
            vals=(Y[:,i]*Z[:,j])%p
            if min(i,j)<M:
                cols.append(np.r_[-(min(i,j)+1)*vals,vals])
            else:
                cols.extend([np.r_[vals,vals*0],np.r_[vals*0,vals]])
    A=np.stack(cols,axis=1)%p
    assert A.shape==(2*N,2*b*c-M*(b+c))
    assert reduce(A,False)==A.shape[1]
    return A.shape[1]
if __name__=="__main__":
    accepted=nondiv=rankcount=maxrank=0
    for a in range(6,31,2):
        for b in range(a,101):
            for c in range(b+1,a+b-2):
                r=gate(a,b,c)
                if not r:continue
                accepted+=1
                m,t=divmod(r,a//2)
                nondiv+=int(t!=0)
                if b<=16:
                    for M in range(m,m+1+int(t!=0)):
                        z=test(a,b,c,M,r);rankcount+=1;maxrank=max(maxrank,z)
    print("gate, including nondivisible, GF1009 tests seed 1, max columns",accepted,nondiv,rankcount,maxrank)
