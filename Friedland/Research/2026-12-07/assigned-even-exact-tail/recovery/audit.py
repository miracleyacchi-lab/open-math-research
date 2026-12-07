"""Global common-factor checks and exact arithmetic for the assigned square parent."""
import numpy as np
from verify import rank,grid_matrix
from math import isqrt

def cd(x,y): return -(-x//y)
def R(a,m): return cd(a*m*m,a+2*m-2)
def divisors(d):
    return [i for i in range(1,d+1) if d%i==0]

def global_grid(d,P,Q,p,seed,dense=False):
    s=d+1;a=2*s;m=P*Q-d;g=m//P;f=m//Q;r=s*g*f
    rng=np.random.default_rng(seed)
    X=rng.integers(p,size=(g,f,s,2),dtype=np.int64)
    Y=rng.integers(p,size=(g,f,s,P),dtype=np.int64)
    Z=rng.integers(p,size=(g,f,s,Q),dtype=np.int64)
    for i in range(g):
        for j in range(f):
            ii=[u for u in range(g) if u!=i];jj=[v for v in range(f) if v!=j]
            fac=(X[i,j],Y[i,j],Z[i,j],np.transpose(X[ii,j],(1,0,2)),np.transpose(Z[ii,j],(1,0,2)),np.transpose(X[i,jj],(1,0,2)),np.transpose(Y[i,jj],(1,0,2)))
            for t in range(s):
                if rank(grid_matrix(d,P,Q,fac,t),p)!=2*P*Q:return None
    rr=None
    if dense:
        I,J,K=np.array([(i,j,k) for i in range(a) for j in range(m) for k in range(m)]).T
        cols=[]
        for i in range(g):
            for j in range(f):
                for t in range(s):
                    x=np.zeros(a,dtype=np.int64);x[2*t:2*t+2]=X[i,j,t]
                    y=np.zeros(m,dtype=np.int64);y[i*P:(i+1)*P]=Y[i,j,t]
                    z=np.zeros(m,dtype=np.int64);z[j*Q:(j+1)*Q]=Z[i,j,t]
                    for k in range(a):cols.append((I==k)*y[J]*z[K])
                    for k in range(m):cols.append((J==k)*x[I]*z[K])
                    for k in range(m):cols.append((K==k)*x[I]*y[J])
        A=np.asarray(cols,dtype=np.int64).T
        rr=rank(A,p);assert rr==a*m*m
    return (a,m,r),g*f*s,rr

def main():
    checks=0;starts=0
    for d in range(4,10004):
        s=d+1;a=2*s;M=d*(s*d-1);r=(s*d-1)**2
        assert r==R(a,M)==s*(M-d)+1
        for h in (2,3,4,13,1000000):
            assert R(a,M+h)==r+s*h and r>=s*(M-s+1)
            checks+=1
        m=d*(d-1);r=s*(d-1)**2
        assert m>=a and r==R(a,m) and r*(a+2*m-2)==a*m*m
        assert R(a,d*d-1)==r+s*(d-1)
        for h in (0,2,d-1):assert R(a,m+h)==r+s*h
        starts+=1
    n=0;by=[];covered=0
    for d in range(4,50):
        s=d+1;a=2*s;seeds=set();widths=set()
        for P in divisors(d):
            for Q in divisors(d):
                m=P*Q-d
                if m<a:continue
                g=m//P;f=m//Q
                assert P*g==Q*f==m and min(g,f)>=2
                r=s*g*f;assert R(a,m)==r and r*(a+2*m-2)==a*m*m
                k=s*d*d//(P*Q);assert k>=2 and k*P*Q==s*d*d
                end=cd(s*d*d,k-1)-d-1
                assert end>=m and R(a,end)==r+s*(end-m)
                seeds.add(m);widths.add(m);widths.update(range(m+2,end+1))
        n+=len(seeds);covered+=len(widths)
        if d in (4,5,8,9,12,18,24,30,48):by.append((a,len(seeds),sorted(seeds),len(widths)))
    print('TAIL_ARITHMETIC',checks,'SMALLER_PERFECT_FAMILY',starts)
    print('FACTORED_SEEDS_A10_TO_100',n,'WIDTHS_FROM_THEM',covered)
    print('SELECTED',by,flush=True)
    total=literal=0
    for p in (10007,10009):
        for d,P,Q in ((4,4,4),(5,5,5),(8,8,4),(10,5,10)):
            for seed in range(400,440):
                data=global_grid(d,P,Q,p,seed,dense=(d==4))
                if data is not None:break
            else:raise RuntimeError((p,d,P,Q))
            fmt,ncell,rr=data;total+=ncell;literal+=rr is not None
            print('GLOBAL',p,fmt,'local_pair_cells',ncell,'literal_rank',rr,'seed',seed,flush=True)
    print('GLOBAL_TOTAL',total,'LITERAL',literal,flush=True)
if __name__=='__main__':main()
