"""Independent coverage check and three literal tangent minors over F_1009.
Run with assertions enabled; arguments are seven.log, eight.log in order."""
import sys
from collections import Counter,defaultdict
import numpy as np
P=1009

def inputs(a,b,c,r,f,L,seed,lag):
    def source():
        z=seed
        while True:
            z=48271*z%2147483647
            yield z
    g=source()
    X=[];Y=[]
    for _ in range(r):
        X.append([1]+[next(g)%P for _ in range(a-1)])
        Y.append([1]+[next(g)%P for _ in range(b-1)])
    Z=np.zeros((r,c),dtype=np.int64)
    Z[:c]=np.eye(c,dtype=np.int64)
    for j in range((c*f+L-1)//L):
        for i in range(c):
            if i*f < (j+1)*L+lag and (i+1)*f > j*L-lag:
                Z[c+j,i]=1+next(g)%(P-1)
    for j in range(c+(c*f+L-1)//L,r):
        Z[j,0]=1
    return np.array(X),np.array(Y),Z
def raw(a,b,c,seed,lag):
    L=a+b-2
    r=(a*b*c+L+c-1)//(L+c)
    E=a*b-r
    f=E-L
    X,Y,Z=inputs(a,b,c,r,f,L,seed,lag)
    rows=[]
    for xx,yy,zz in zip(X,Y,Z):
        for t in range(3):
            dims=[a,b,c]
            vec=[xx,yy,zz]
            for u in np.eye(dims[t],dtype=np.int64):
                vec[t]=u
                rows.append(np.kron(np.kron(vec[0],vec[1]),vec[2])%P)
    A=np.array(rows,dtype=np.int64)
    h,N=A.shape
    assert h==r*(a+b+c) and N==a*b*c
    for j in range(N):
        i=next(i for i in range(j,h) if A[i,j])
        A[[i,j]]=A[[j,i]]
        A[j,j:]=A[j,j:]*pow(int(A[j,j]),-1,P)%P
        for s in range(j+1,h,64):
            B=A[s:s+64,j:]
            B[:]=(B-B[:,0,None]*A[j,j:])%P
        assert A[j,j]==1 and not np.any(A[j+1:,j])
    print("raw",a,b,c,"f",f,"L",L,"rank",N)
def verify(a,path):
    target=defaultdict(list)
    for b in range(a,78):
        L=a+b-2
        for c in range(L+1,(a-1)*(b-1)):
            R=(a*b*c+L+c-1)//(L+c)
            E=a*b-R
            if E>2*b:target[(a,b,E)].append(c)
    seen=set();total=peak=0
    seeds=Counter();branches=Counter();triples=0
    with open(path,encoding='ascii') as h:
        for row in h:
            aa,b,c,E,seed,lag,M,H=map(int,row.split())
            key=aa,b,E
            assert key in target and key not in seen and c==max(target[key])
            seen.add(key)
            L=a+b-2
            f=E-L
            assert H==c*f and 1<=seed<=12 and 0<M<=3000
            assert lag==min(6*f,(max(6,(f-L+9)//2) if f>=L-3 else 0)+(seed-1)*(f//4+1))
            total+=H;peak=max(peak,M);seeds[seed]+=1;triples+=len(target[key])
            branches['low' if f<L else 'equal' if f==L else 'high']+=1
            if (aa,b,c) in {(7,7,17),(7,8,15),(8,8,15)}:
                raw(aa,b,c,seed,lag)
    assert seen==set(target)
    print("axis",a,"maxima",len(seen),"triples",triples,"peak",peak,"sum_columns",total,
          "seeds",sorted(seeds.items()),"f_vs_L",sorted(branches.items()))
if __name__=='__main__':
    assert len(sys.argv)==3
    verify(7,sys.argv[1])
    verify(8,sys.argv[2])
