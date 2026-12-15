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
def data(a,b,c):
    s=a//2;L=a+b-2
    assert a==2*s and a>=6 and b>=a and L<c<(a-1)*(b-1)
    r=(a*b*c+L+c-1)//(L+c)
    if r%s:return
    m=r//s;D=m-b;k=b-D;ell=c-m
    assert k>0 and b<m and r>c
    assert m*(D+2*(s-1))-k*ell==m*(L+c)-2*b*c>=0
    w=s-1 if k<=2 else min(s-1,D//(k-2))
    h=ell-w*m
    if h>0:
        assert w<s-1
        R=D-w*(k-2);N=(s-2-w)*m
        assert 0<=R<k-2 and m*(R+2)+2*N>=k*h
        if N:assert D<(s-2)*(k-2) and s*k-L>k-2 and r-c>=(k-1)//2
    return s,r,m,D,k,ell,w,h
def rankcheck(a,b,c,seed=1):
    s,r,m,D,k,L,w,h=data(a,b,c)
    gen=np.random.Generator(np.random.PCG64(seed))
    def rnd(*shape):return gen.integers(0,p,shape).astype(np.float64)
    t=np.arange(1,m+1,dtype=int)
    Y=rnd(s,m,b);Z=rnd(s,m,c)
    Q=[];P=[];W=[]
    for u in range(s):
        Q.append(reduce(Z[u])[1])
        P.append(reduce(np.hstack((Y[u],Y[u]*t[:,None]))%p)[1])
        W.append(reduce(Y[u])[0])
        assert P[u].shape==(2*b,k) and Q[u].shape==(c,L) and W[u].shape==(D,m)
    matrix=[]
    for u in range(s):
        mixed=rnd(m,2)
        for i in range(m):
            B=np.zeros((D+2*(s-1),s*k*L))
            for j in range(1,s):
                g=(u+j)%s
                z=Z[u,i:i+1]@Q[g]%p
                test=np.zeros((2,2*b))
                test[0,:b]=test[1,b:]=Y[u,i]
                sl=slice(g*k*L,(g+1)*k*L)
                B[2*j-2:2*j,sl]=np.kron((test@P[g])%p,z)%p
                if j>w+1:continue
                if j<=w:
                    X=np.c_[t*t,np.zeros(m)]
                else:X=mixed
                A=np.array([(X[l]-X[i])*inv[(t[l]-t[i])%p]%p for l in range(m)])
                rows=(A[:,:,None]*Y[u,:,None,:]).reshape(m,-1)%p
                rows=W[u]@rows%p
                B[-D:,sl]=np.kron(rows@P[g]%p,z)%p
            matrix.append(B)
    V=np.vstack(matrix)
    assert V.shape==(r*(D+2*(s-1)),s*k*L)
    z=reduce(V,False)
    print(a,b,c,r,w,h,seed,V.shape[0],V.shape[1],z,flush=True)
    assert z==V.shape[1]
if __name__=="__main__":
    cases=complete=extra=0
    for a in range(6,31,2):
        for b in range(a,71):
            for c in range(a+b-1,(a-1)*(b-1)):
                z=data(a,b,c)
                if z:
                    cases+=1
                    complete+=z[-1]<=0
                    extra+=z[-1]>0 and z[-2]<z[0]-2
    print("route, complete-only, with-extra",cases,complete,extra)
    print("a b c r fullRecipients remainingLength seed rows columns rank")
    for case in [(6,6,13),(6,6,18),(6,7,25),(8,8,17),(8,8,29),(8,8,39),
                 (8,9,37),(8,9,49),(10,10,22),(10,10,41),(10,10,68),(10,11,81)]:
        rankcheck(*case)
