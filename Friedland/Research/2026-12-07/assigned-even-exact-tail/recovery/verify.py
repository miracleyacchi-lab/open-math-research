"""Exact modular witnesses for arbitrary-width paired borders and factored grids.
Rows and columns are literal projected tangent/arm matrices at genuine factors.
"""
import numpy as np

def rank(A,p):
    A=np.asarray(A,dtype=np.int64).copy()%p
    m,n=A.shape; r=0
    for j in range(n):
        if r==m:break
        z=np.flatnonzero(A[r:,j])
        if not len(z):continue
        i=r+int(z[0]);A[[r,i]]=A[[i,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        ids=np.flatnonzero(A[r+1:,j])+r+1
        A[ids,j:]=(A[ids,j:]-A[ids,j:j+1]*A[r,j:])%p
        r+=1
    return r

def unit(n,i):
    x=np.zeros(n,dtype=np.int64);x[i]=1;return x

def border_factors(s,m,h,p,seed,target=None):
    rng=np.random.default_rng(seed);a=2*s;b=m+h;R=m-s+1
    old=[];extra=[]
    reserve={k:i for i,k in enumerate(k for k in range(s) if k!=target)}
    for k in range(s):
        for j in range(R):
            x=np.zeros(a,dtype=np.int64)
            if target is None:
                x[2*k:2*k+2]=rng.integers(p,size=2);y=rng.integers(p,size=m);z=rng.integers(p,size=m)
            else:
                x[2*k:2*k+2]=[0,1];y=unit(m,s-1+j);z=y.copy()
            old.append((k,x,y,z))
        for j in range(h):
            x=np.zeros(a,dtype=np.int64)
            if target is None:
                x[2*k:2*k+2]=rng.integers(p,size=2);y=rng.integers(p,size=b);z=rng.integers(p,size=b)
            else:
                x[2*k:2*k+2]=[1,j+1];y=unit(b,j);z=unit(b,j if k==target else (j+1)%h)
                if k!=target:y[h+reserve[k]]=z[h+reserve[k]]=1
            extra.append((k,x,y,z))
    return old,extra

def border_matrix(s,m,h,old,extra,target=None):
    a=2*s;b=m+h;n=a if target is None else 2
    I,J,K=np.array([(i,j,k) for i in range(n) for j in range(b) for k in range(b) if j<h or k<h]).T
    cols=[]
    for owner,x,y,z in extra:
        for i in range(n):cols.append((I==i)*y[J]*z[K])
        if target is None or owner==target:
            xx=x if target is None else x[2*target:2*target+2]
            for j in range(b):cols.append((J==j)*xx[I]*z[K])
            for k in range(b):cols.append((K==k)*xx[I]*y[J])
    for owner,x,y,z in old:
        if target is not None and owner!=target:continue
        xx=x if target is None else x[2*target:2*target+2]
        yp=np.r_[np.zeros(h,dtype=np.int64),y];zp=np.r_[np.zeros(h,dtype=np.int64),z]
        for j in range(h):cols.append((J==j)*xx[I]*zp[K])
        for k in range(h):cols.append((K==k)*xx[I]*yp[J])
    return np.array(cols,dtype=np.int64).T

def grid_factors(d,P,Q,prime,seed,target=None):
    s=d+1;m=P*Q-d;g=m//P;f=m//Q
    assert d%P==d%Q==0 and g>=2 and f>=2
    rng=np.random.default_rng(seed)
    # Row groups of width P, column groups of width Q, with s points per cell.
    x0=rng.integers(prime,size=(s,2));y0=rng.integers(prime,size=(s,P));z0=rng.integers(prime,size=(s,Q))
    xu=rng.integers(prime,size=(s,g-1,2));zu=rng.integers(prime,size=(s,g-1,Q))
    xv=rng.integers(prime,size=(s,f-1,2));yv=rng.integers(prime,size=(s,f-1,P))
    # Avoid coincident projective arm lines in the common test.
    for k in range(s):
        slopes=rng.choice(prime,size=g+f-1,replace=False)
        x0[k]=[1,slopes[0]]
        xu[k,:,0]=1;xu[k,:,1]=slopes[1:g]
        xv[k,:,0]=1;xv[k,:,1]=slopes[g:]
    if target is not None:
        x0[target]=[1,0];y0[target]=unit(P,0);z0[target]=unit(Q,0)
        for j in range(1,g):xu[target,j-1]=[1,j];zu[target,j-1]=unit(Q,j)
        for i in range(1,f):xv[target,i-1]=[1,g+i];yv[target,i-1]=unit(P,i)
        rad=[(unit(P,i),unit(Q,j)) for i in range(f,P) for j in range(g,Q)]
        # Pair the two strips, avoiding the common marked direction at center.
        # Left cells (i,j') with marked row i; right cells (i',j) with marked col j.
        left=[(i,jj) for i in range(f) for jj in range(g,Q)]
        right=[(ii,j) for j in range(g) for ii in range(f,P)]
        N=len(left);assert N==len(right)>0
        badleft=Q-g;badright=P-f
        assert badleft+badright<=N
        right=right[badright:]+right[:badright]
        for (i,jj),(ii,j) in zip(left,right):
            assert i!=0 or j!=0
            rad.append((unit(P,i)+unit(P,ii),unit(Q,j)+unit(Q,jj)))
        assert len(rad)==d
        for j,(y,z) in zip((j for j in range(s) if j!=target),rad):y0[j]=y;z0[j]=z
    return x0,y0,z0,xu,zu,xv,yv

def grid_matrix(d,P,Q,factors,target):
    x0,y0,z0,xu,zu,xv,yv=factors
    I,J,K=np.array([(i,j,k) for i in range(2) for j in range(P) for k in range(Q)]).T
    cols=[]
    for y,z in zip(y0,z0):
        for i in range(2):cols.append((I==i)*y[J]*z[K])
    for x,z in [(x0[target],z0[target])]+list(zip(xu[target],zu[target])):
        for j in range(P):cols.append((J==j)*x[I]*z[K])
    for x,y in [(x0[target],y0[target])]+list(zip(xv[target],yv[target])):
        for k in range(Q):cols.append((K==k)*x[I]*y[J])
    return np.array(cols,dtype=np.int64).T

def main():
    counts=dict(border_explicit=0,border_common=0,border_literal=0,grid_explicit=0,grid_common=0)
    for p in (1009,1013):
        for s in range(2,7):
            for h in (2,3,4,5,7):
                m=2*s+int(h%2==1);rows=2*h*(2*m+h)
                old,extra=border_factors(s,m,h,p,100,target=0)
                A=border_matrix(s,m,h,old,extra,0);assert rank(A,p)==rows
                counts['border_explicit']+=1
                for seed in range(100,150):
                    old,extra=border_factors(s,m,h,p,seed)
                    rr=[rank(border_matrix(s,m,h,old,extra,k),p) for k in range(s)]
                    if all(x==rows for x in rr):break
                else:raise AssertionError((s,m,h,p,rr))
                counts['border_common']+=s
                if (s,h) in ((2,3),(3,4),(4,3),(5,5)):
                    B=border_matrix(s,m,h,old,extra);assert rank(B,p)==s*rows
                    counts['border_literal']+=1
                print('BORDER',p,s,m,h,'local rows',rows,'groups',s,'seed',seed,flush=True)
        for d,P,Q in [(j,j,j) for j in range(4,11)]+[(8,8,4),(10,5,10),(12,6,12),(18,9,9),(24,12,12),(30,10,10)]:
            assert P*Q-d>=2*d+2
            A=grid_matrix(d,P,Q,grid_factors(d,P,Q,p,100,target=0),0)
            assert rank(A,p)==2*P*Q
            counts['grid_explicit']+=1
            for seed in range(100,150):
                fac=grid_factors(d,P,Q,p,seed)
                rr=[rank(grid_matrix(d,P,Q,fac,k),p) for k in range(d+1)]
                if all(x==2*P*Q for x in rr):break
            else:raise AssertionError((d,P,Q,p,rr))
            counts['grid_common']+=d+1
            print('GRID',p,'d',d,'widths',P,Q,'rank per pair',2*P*Q,'groups',d+1,'seed',seed,flush=True)
    print('ALL_CHECKS',counts,flush=True)
if __name__=='__main__':main()
