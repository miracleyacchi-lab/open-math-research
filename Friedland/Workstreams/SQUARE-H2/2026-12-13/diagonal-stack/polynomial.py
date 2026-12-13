"""Use the earlier polynomial bases with the full 107 diagonal stacks."""
from verify107 import cases, P, eliminate
from slices import reduction
import numpy as np

def product(nodes):
    p=np.array([1],dtype=np.int64)
    for t in nodes:
        p=np.convolve(p,[-t,1])%P
    return p

def core(a,h,k):
    s=h-1
    ts=[pow(11,i,P) for i in range(k)]
    assert len(set(ts))==len({pow(t,s,P) for t in ts})==k
    Y=np.array([[pow(t,u,P) for u in range(h)] for t in ts],dtype=np.int64).reshape(k,h)
    Z=np.array([[pow(t,u*s,P) for u in range(h)] for t in ts],dtype=np.int64).reshape(k,h)
    K=[]
    for i in range(a):
        cols=[]
        if i>=k:
            for j in range(s):
                v=np.zeros((h,h),dtype=np.int64)
                v[s,j],v[0,j+1]=1,-1
                cols.append(v)
            f=product(ts)
            for j in range(s*h-k+1):
                v=np.zeros((h,h),dtype=np.int64)
                for e,x in enumerate(f):
                    b=min(s,(e+j)//s)
                    v[e+j-s*b,b]+=x
                cols.append(v)
        else:
            t=ts[i]
            b=pow(t,s,P)
            f=product(ts[:i]+ts[i+1:])
            for j in range(s*s-k+1):
                v=np.zeros((h,h),dtype=np.int64)
                for e,x in enumerate(f):
                    w,u=divmod(e+j,s)
                    v[u:u+2,w:w+2]+=x*np.array([[t*b,-t],[-b,1]],dtype=np.int64)
                cols.append(v)
        M=np.asarray(cols,dtype=np.int64).reshape(-1,h*h).T%P
        assert M.shape[1]==h*h-k-(2*s if i<k else 0)
        assert not (np.einsum('ti,tj->tij',Y,Z).reshape(k,h*h)@M%P).any()
        if i<k:
            assert not (np.kron(np.eye(h,dtype=np.int64),Z[i])@M%P).any()
            assert not (np.kron(Y[i],np.eye(h,dtype=np.int64))@M%P).any()
        K.append(M)
    return Y,Z,K

def run(c,red):
    a,m,h,q,k,d,n,L=[c[t] for t in ('a','m','h','q','k','d','N','templates')]
    assert a*q+k==(a*m*m+a+2*m-3)//(a+2*m-2) and m==2*q+h
    assert max(n,a,h*h,2*h+1,4*k)*P**3 < 2**60
    Y,Z,K=core(a,h,k)
    sizes=[t.shape[1] for t in K]
    assert sum(sizes)==n
    gen=red.RNG(c['seed'])
    gen.draw(2*k*h)
    pool=[]
    for j in range(L):
        factors=gen.draw(a*(a+2*h+4)).reshape(a,-1)
        M,E=red.template(factors,Y,Z,K)
        assert M.shape==(d,n) and E==a*max(0,2*h+2-a)
        pool.append(M)
    for s in range(173,181):
        w=1+red.RNG(s).draw(q*a).reshape(q,a)%1008
        mat=np.vstack([pool[i%L]*np.repeat(w[i],sizes)%P for i in range(q)])
        r=eliminate(mat,n)[0]
        if r==n:
            return s
    raise ArithmeticError((a,m,r,n))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    red=reduction()
    assert red.P==P and all(P%i for i in range(2,32))
    total=0
    for i,c in enumerate(cases()):
        t=run(c,red)
        print('PASS',i,c['a'],c['m'],c['N'],'scale',t,flush=True)
        total+=c['N']
    print('ALL_OK',i+1,'columns',total)
