"""Integral scalar decisions and genuine chain witnesses through E=2b. Do not use -O."""
def ceildiv(x,y):
    return (x+y-1)//y
def simple_k(L,E,c):
    f=E-L
    return max(ceildiv(E*E,L*f),ceildiv(E*f*(c-L)+c*L*L,L*f*(c-L)))
def precise_k(L,E,c,r):
    k=0
    for w in range(1,L):
        g=ceildiv((r-E-(c-L))*w+1,c-w)
        for s in range(max(1,g),E-L+1):
            p=w+s
            k=max(k,1+((E-p)*p-max(0,1+r*w-c*p))//((L-w)*s))
    return k
def fit(a,b,E,k):
    if k<=0:return True
    if k<3:k=3
    if k>a:return False
    b0=b-k
    for t in range(min(a+k-2,E-b0-1),max(0,E-2*b0)-1,-1):
        n=(a-1)*k-t
        if n<=b0 and (a-2)*(2*b0-E+t)>=b0: return True
        p=max(k,t-k+1)
        if p<a and p*k-k>=t and (a-p)*(b0//2)>=n and b0//2>=k:return True
    return False
def cases(n=350):
    nr=co=0
    ans=[]
    for a in range(7,n):
        for b in range(a,n):
            L=a+b-2
            for E in range(3*b//2+1,2*b+1):
                f=E-L
                if f<=9 or L>=f*f-2*f:continue
                r=a*b-E
                lo=max(L+1,(r-1)*L//(E+1)+1)
                hi=min((a-1)*(b-1)-1,r*L//E)
                if lo>hi:continue
                nr+=1
                k=simple_k(L,E,lo)
                if fit(a,b,E,k):continue
                co+=1
                ks=[]
                for c in range(lo,hi+1):
                    k=precise_k(L,E,c,r)
                    if not fit(a,b,E,k):ks.append((c,k))
                if ks:ans.append([a,b,E,max(i[1] for i in ks),ks])
    return nr,co,ans
import numpy as np
P=1009
def null(A):
    A=np.array(A,dtype=np.int64,copy=True)
    m,n=A.shape
    piv=[]
    for j in range(n):
        i=len(piv)
        if i==m:break
        nz=np.flatnonzero(A[i:,j])
        if not nz.size:continue
        h=i+nz[0]
        if i!=h:A[[h,i]]=A[[i,h]]
        A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,P)%P
        A[i+1:,j+1:] -= A[i+1:,j,None]*A[i,None,j+1:]
        A[i+1:,j+1:] %= P
        A[i+1:,j]=0
        piv.append(j)
    free=sorted(set(range(n))-set(piv))
    N=np.zeros((n,len(free)),dtype=np.int64)
    N[free]=np.eye(len(free),dtype=np.int64)
    for i in range(len(piv)-1,-1,-1):
        j=piv[i]
        N[j]=(-A[i,j+1:]@N[j+1:])%P
    return N
def chain(a,b,c,seed):
    L=a+b-2
    r=ceildiv(a*b*c,L+c)
    E=a*b-r
    f=E-L
    assert 0<f<L and c*f<=(r-c)*L
    rng=np.random.Generator(np.random.PCG64(seed))
    X=rng.integers(0,P,size=(r,a),dtype=np.int64)
    Y=rng.integers(0,P,size=(r,b),dtype=np.int64)
    pairs=(X[:,:,None]*Y[:,None,:]).reshape(r,a*b)
    N=null(pairs)
    if N.shape[1]!=E:return -1
    assert not np.any((pairs@N)%P)
    W=N.reshape(a,b,E)
    def C(i):
        return np.concatenate((np.einsum('ijk,j->ik',W,Y[i]),np.einsum('ijk,i->jk',W,X[i])),axis=0)%P
    carry=None
    for j in range(ceildiv(c*f,L)):
        left=j*L
        right=min(c*f,left+L)
        src=[]
        if carry is not None:
            src.append(carry)
        for i in range(ceildiv(left,f),ceildiv(right,f)):
            V=C(i)
            K=null(V)
            if K.shape[1]!=f:return -2
            assert not np.any((V@K)%P)
            src.append(K)
        M=(C(c+j)@np.concatenate(src,axis=1))%P
        B=null(M)
        if right%f==0:
            if B.shape[1]:return j
            carry=None
        else:
            if B.shape[1]!=f-right%f or null(B[-f:]).shape[1]:return j
            carry=src[-1]@B[-f:]%P
    assert carry is None
    return None

def run(job):
    a,b,E,k,l=job
    c=l[-1][0]
    L=a+b-2
    assert a*b-ceildiv(a*b*c,L+c)==E
    for seed in range(1,100):
        if chain(a,b,c,seed) is None:
            return [a,b,E,k,c,seed,len(l),c*(E-L)]
    raise AssertionError(job)
if __name__=='__main__':
    import json,sys
    from multiprocessing import Pool
    nr,co,ans=cases()
    print("scalar_ranges",nr,"second_pass",co,"chain_targets",len(ans),"covered_c",sum(len(i[-1]) for i in ans),flush=True)
    print("a,b,E,largest_needed_k,c,seed,count_c,rank",flush=True)
    result=[]
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 1) as pool:
        for record in pool.imap(run,ans):
            result.append(record)
            print(json.dumps(record,separators=(',',':')),flush=True)
    assert len(result)==len(ans)
    print("PASS",len(result),"largest_a",max(x[0] for x in result),"largest_b",max(x[1] for x in result),"largest_seed",max(x[5] for x in result),"sum_columns",sum(x[-1] for x in result))
