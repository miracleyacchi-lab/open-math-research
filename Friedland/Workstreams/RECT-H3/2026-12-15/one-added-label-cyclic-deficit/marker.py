# Exact GF(1009) regression for G37 §3. Quotient matrices are
# specialization tests, not asserted actual full tensor witnesses.
import numpy as np
from itertools import combinations,islice
from literal import rank_reduce, P
def matmul(x,y):return (x@y)%P
def run(a,b,c):
    s=a//2;L=a+b-2;m=(2*b*c)//(L+c);k=2*b-m
    D=m-b;H=s*k-L;w,d=divmod(D,k-2);j=(H+3)//2
    assert w==s-2 and d==k-2-H and m<P
    t=np.arange(1,m+1,dtype=np.int64)
    # H0 monic, descending coefficients
    coeff=[1]
    for x in t:
        co=[0]*(len(coeff)+1)
        for i,y in enumerate(coeff):co[i]=(co[i]+y)%P;co[i+1]=(co[i+1]-int(x)*y)%P
        coeff=co
    ev=np.zeros((m,m),dtype=np.int64);ev[0]=1
    for z in range(1,m):ev[z]=(t*ev[z-1]+coeff[z])%P
    marks=[k+2*i+1 for i in range(D)]
    preds=[z-1 for z in marks]
    retain=[i for i in range(m) if i not in marks]
    Y=ev[retain]
    left=np.concatenate([ev.T,np.eye(m,dtype=np.int64)],axis=1)
    rank,rr,piv=rank_reduce(left,True);assert rank==m and piv==list(range(m))
    W=rr[:,m:][marks]
    assert not matmul(W,Y.T).any()
    ext=matmul(W*t,Y.T)
    expected=np.zeros_like(ext)
    expected[np.arange(D),[retain.index(z) for z in preds]]=1
    assert np.array_equal(ext,expected)
    # Full-recipient test and actual divided differences with diagonal
    # completed by the A row, using t^2 perturbation.
    for i in range(m):
        actual=matmul(W*(t+t[i]),Y.T)
        assert np.array_equal(actual,expected)
    for g in range(w):
        p1=np.zeros((k,b),dtype=np.int64);p2=p1.copy()
        p1[-2,0]=1;p2[-1,0]=1
        for z in range(k-2):p1[z,retain.index(preds[g*(k-2)+z])]=1
        test=matmul(expected,p1.T)
        for i in range(m):
            ordinary=np.stack([matmul(p1,Y[:,i]),matmul(p2,Y[:,i])])
            assert rank_reduce(np.concatenate((ordinary,test),axis=0))[0]==k
        assert not test[:g*(k-2)].any() and not test[(g+1)*(k-2):].any()
    p1=np.zeros((k,b),dtype=np.int64);p2=p1.copy()
    for z in range(d):p1[z,retain.index(preds[w*(k-2)+z])]=1
    for z in range(j):p1[d+z,z]=1
    for z in range(k-d-j):p2[d+j+z,z]=1
    marker=matmul(expected[w*(k-2):],p1.T)
    assert rank_reduce(marker)[0]==d
    subsets=list(islice(combinations(range(m),j),64))
    subsets += [tuple(range(m-j,m))]
    for subset in subsets:
        ords=np.concatenate([matmul(p1,Y[:,subset]).T,matmul(p2,Y[:,subset]).T])
        assert rank_reduce(np.concatenate((marker,ords)))[0]==k
    print((a,b,c),'m,k,d,H,j',m,k,d,H,j,'all marker identities',m,'specified subsets',len(subsets),'PASS')
if __name__=='__main__':
    for shape in ((6,7,28),(6,72,345)):run(*shape)
