"""Exact replay: codimension-two normal batches. No floating-point rank tests."""
from helpers import *

@njit
def rowrank(M,P):
    M=M.copy()%P; m,n=M.shape; r=0
    for j in range(n):
        i=r
        while i<m and M[i,j]==0: i+=1
        if i==m: continue
        for k in range(j,n):
            z=M[i,k];M[i,k]=M[r,k];M[r,k]=z
        x=M[r,j];v=1;e=P-2
        while e:
            if e%2: v=v*x%P
            x=x*x%P;e//=2
        for k in range(j,n):M[r,k]=M[r,k]*v%P
        for i in range(r+1,m):
            z=M[i,j]
            if z:
                for k in range(j,n):M[i,k]=(M[i,k]-z*M[r,k])%P
        r+=1
        if r==m: break
    return r

def rr(A,P):return int(rowrank(np.asarray(A,np.int64),P))
def det_mod(A,P):
    A=np.array(A,np.int64,copy=True)%P;n=A.shape[0];det=1
    for j in range(n):
        ids=np.flatnonzero(A[j:,j])
        if not len(ids):return 0
        i=j+int(ids[0])
        if i!=j:A[[i,j]]=A[[j,i]];det=-det
        v=int(A[j,j]);det=det*v%P
        f=A[j+1:,j]*pow(v,-1,P)%P
        A[j+1:,j:]=(A[j+1:,j:]-f[:,None]*A[j,None,j:])%P
    return det%P

def core(t,a,P,eta):
    assert a>=4 and t>=3
    e=np.eye(a,dtype=np.int64); z=np.eye(t,dtype=np.int64); g=np.ones(t,np.int64); ell=z[0]-z[1]
    s=np.arange(1,t+1,dtype=np.int64)
    v=np.array([pow(int(i),-1,P) for i in s],np.int64)
    X=[s[i]*e[0]+v[i]*e[2]+e[3] for i in range(t)]; Z=list(z)
    X.append(e[1]+eta*e[0]);Z.append(ell)
    for j in range(1,t-1):X.append(e[1]);Z.append(z[j]-z[-1])
    X.append(e[0]+e[1]);Z.append(g)
    for i in range(4,a):
        for j in range(t-1):X.append(e[i]);Z.append(z[j]-z[-1])
    X=np.array(X)%P;Z=np.array(Z)%P
    p=(a-1)*(t-1)+1-(t-2); assert len(X)==p
    T=[];M0=np.zeros((t,t),np.int64);M=np.zeros_like(M0)
    for i in range(t):
        C=np.zeros((t,2),np.int64);C[i,0]=1
        tau=1-(t if i==0 else 0)
        for j in range(t):
            if i==j:continue
            K=-(int(s[i])+int(s[j]));ki=pow(K%P,-1,P)
            M0[i,j]=(int(s[i])-int(s[j]))*ki%P
            C[j,1]=(1-eta*tau*int(ell[j]))*ki%P
            M[i,j]=(int(s[i])-int(s[j]))*C[j,1]%P
        T.append(C)
    return X,Z,e[3],np.vstack([g,s]),T,M0,M

def reduced_map(S,Y,t,P):
    return stack([np.hstack([int(y)*H%P for y,H in zip(row,S)]) for row in Y],sum(H.shape[1] for H in S))

def verify_square(t,a,P):
    X,Z,star,G,T,M0,M=core(t,a,P,0)
    h=t-2;Y=null(G,P).T
    assert rr(G,P)==2 and rr(Y,P)==h
    if t%2:
        assert rr(M0,P)==t-1 and np.all((M0+M0.T)%P==0)
        n=null(M0,P)[:,0]; assert np.all(n!=0)
        for i in range(t):
            keep=[j for j in range(t) if i!=j]
            assert rr(M0[np.ix_(keep,keep)],P)==t-1
        Mprime=(core(t,a,P,1)[-1]-M0)%P
        deriv=int(n@Mprime@n%P)
        assert deriv==(-t*int(n[0])*int(M0[0,1])*int(n[1]))%P!=0
        _,N=normals(X,Z,P);S=evaluated(N[:t],star,t,P)
        assert all(H.shape[1]==h for H in S)
        assert rr(reduced_map(S,Y,t,P),P)==t*h-1
        cofactor=-det_mod(M0[1:][:,[0]+list(range(2,t))],P)%P
        assert cofactor!=0
        for e in [0,1,2,3,7]:
            assert det_mod(core(t,a,P,e)[-1],P)==(-t*e*(1-e)*int(M0[0,1])*cofactor)%P
        eta=2
        assert rr(core(t,a,P,eta)[-1],P)==t
    else:
        assert rr(M0,P)==t;eta=0;deriv=None
    X,Z,star,G,T,M0,M=core(t,a,P,eta);V,N=normals(X,Z,P);S=evaluated(N[:t],star,t,P)
    assert V.shape==(a*t,a*t-len(X))
    for H,C in zip(S,T):
        assert H.shape==(t,h) and rr(H,P)==h and rr(C,P)==2 and np.all(C.T@H%P==0)
    assert rr(M,P)==rr(M.T,P)==t
    K=reduced_map(S,Y,t,P);assert K.shape==(t*h,t*h) and rr(K,P)==rr(K.T,P)==t*h
    D=np.vstack([np.hstack([int(G[j,i])*C.T for j in range(2)]) for i,C in enumerate(T)])%P
    assert rr(D,P)==2*t
    literal=0
    if t<=7 and a<=5:
        p=len(X); YY=np.zeros((h,p),np.int64);YY[:,:t]=Y
        J=jac(X,np.eye(p,dtype=np.int64),Z,[star]*h,YY,P)
        actual=sum(H.shape[1] for H in N)
        assert rr(J,P)==a*p*t-actual+t*h;literal=1
    print('square',P,'a,t',a,t,'eta',eta,'derivative pairing',deriv,'rank',t*h,'literal',literal,flush=True)
    return literal

def partition(s,g):
    assert 1<=g<=s
    m,r=divmod(s,g);return [m+1]*r+[m]*(g-r)

def forest_rows(s,g,t):
    arr=[];start=0
    for m in partition(s,g):
        for i in range(start+1,start+m):
            row=np.zeros(s,np.int64);row[i]=1;row[start]=-1;arr.append(row)
        start+=m
    return np.array(arr,np.int64).reshape((-1,s))

def remainder_rows(s,t,rounding):
    assert 1<=s<t and t%2==1
    q=(s*(t-2)+(t-1 if rounding else 0))//t;g=s-q
    if g==0:return np.eye(s,dtype=np.int64)
    return forest_rows(s,g,t)

def generic(a,t,P,rng):
    h=t-2;p=(a-1)*(t-1)+1-h;star=np.eye(a,dtype=np.int64)[3];Nfull,s=divmod(p,t)
    for attempt in range(20):
        X=rng.integers(1,P,(p,a));Z=rng.integers(1,P,(p,t));V,N=normals(X,Z,P);S=evaluated(N,star,t,P)
        if V.shape!=(a*t,a*t-p) or any(H.shape!=(t,h) or rr(H,P)!=h for H in S):continue
        base=[]
        for g in range(Nfull):
            for retry in range(10):
                Y=rng.integers(1,P,(h,t));K=reduced_map(S[g*t:(g+1)*t],Y,t,P)
                if rr(K,P)==t*h:break
            else:break
            full=np.zeros((h,p),np.int64);full[:,g*t:(g+1)*t]=Y;base.extend(full)
        else:
            tests=0;literal=0
            for rounding in [False,True]:
                rows=list(base)
                if s:
                    R=remainder_rows(s,t,rounding);Q=np.zeros((len(R),p),np.int64);Q[:,-s:]=R;rows.extend(Q)
                Y=np.array(rows,np.int64).reshape((-1,p));K=reduced_map(S,Y,t,P)
                target=min(p*h,t*len(Y))
                if rr(K,P)!=target:break
                assert len(Y)==(p*h+(t-1 if rounding else 0))//t
                if not rounding:
                    for j in range(len(Y)+1):
                        assert rr(K[:j*t],P)==j*t;tests+=1
                else:tests+=1
                if a*p*t<=400:
                    J=jac(X,np.eye(p,dtype=np.int64),Z,[star]*len(Y),Y,P)
                    assert rr(J,P)==a*p*t-p*h+target;literal+=1
            else:return tests,literal,attempt
    raise RuntimeError(('generic',a,t,P))

def transform_B(Y,ids,P):
    b=Y.shape[1];p=len(ids);cols=Y[ids].T.copy();basis=[c.copy() for c in cols.T]
    assert rr(cols,P)==p
    for e in np.eye(b,dtype=np.int64):
        if len(basis)==b:break
        C=np.column_stack(basis+[e])
        if rr(C,P)>len(basis):basis.append(e)
    B=np.column_stack(basis);R,piv=rref(np.hstack([B,np.eye(b,dtype=np.int64)]),P)
    assert np.array_equal(R[:,:b],np.eye(b,dtype=np.int64))
    return Y@R[:,b:].T%P

def global_example(a,b,c,t,p,P):
    L=c//t;r=p*L;assert r*(a+b+c-2)==a*b*c and b>=p
    for attempt in range(10):
        rng=np.random.default_rng(100+attempt);X=rng.integers(1,P,(r,a));Y=rng.integers(1,P,(r,b));Z=np.zeros((r,c),np.int64)
        for g in range(L):Z[g*p:(g+1)*p,g*t:(g+1)*t]=rng.integers(1,P,(p,t))
        results=[]
        for g in range(L):
            ids=list(range(g*p,(g+1)*p));dids=[i for i in range(r) if i not in ids]
            if rr(Y[ids].T,P)!=p:break
            YY=transform_B(Y,ids,P); assert np.array_equal(YY[ids],np.eye(b,dtype=np.int64)[:p])
            V,N=normals(X[ids],Z[ids,g*t:(g+1)*t],P);h=t-2;d=a*t-p;D=p*h+d*(b-p)
            if V.shape!=(a*t,d) or any(H.shape!=(a*t,h) for H in N):break
            K=stack([ev(N+[V]*(b-p),X[i],YY[i],t,P) for i in dids],D)
            if rr(K,P)!=D:break
            results.append((a*b*t-D,D,K.shape))
        if len(results)==L:break
    else:raise RuntimeError(('global',a,b,c,P))
    dense=False
    if a*b*c<=600:
        J=jac(X,Y,Z,[],[],P);assert rr(J,P)==a*b*c;dense=True
    print('global',P,(a,b,c),'r',r,'rank',a*b*c,'blocks',results,'dense',dense,'retry',attempt,flush=True)

def main():
    print('numpy',np.__version__,flush=True)
    for P in [1009,1013]:
        squares=lit=0
        for t in range(3,32,2):
            for a in ([4,5,7] if t<=11 else [4]):
                lit+=verify_square(t,a,P);squares+=1
        for t in [4,6,8,10]:lit+=verify_square(t,4,P);squares+=1
        print('square count',P,squares,'literal',lit,flush=True)
        rng=np.random.default_rng(62);cases=tests=literal=retry=0
        for a in range(4,10):
            for t in [3,5,7,9,11]:
                n,l,k=generic(a,t,P,rng);cases+=1;tests+=n;literal+=l;retry+=k
        print('generic',P,'setups',cases,'prefix/ceil tests',tests,'literal',literal,'retries',retry,flush=True)
        global_example(4,12,10,5,10,P)
        global_example(9,34,10,5,30,P)
    count=0
    for t in range(5,300,6):
        for L in range(2,102):
            a=t+4;c=t*L;p=t*(t+1);d=3*t
            b=(t+1)*(c+t+2)//3;r=(t+1)*c
            assert (t+1)*(c+t+2)%3==0
            assert p==(a-1)*(t-1)+1-(t-2) and d==a*t-p and b>=p
            assert a<=c<=b<(a-1)*(c-1)
            assert r*(a+b+c-2)==a*b*c and t*(r-p)==p*(t-2)+d*(b-p)
            count+=1
    print('family arithmetic',count,flush=True)
    print('ALL_CHECKS_PASSED',flush=True)
if __name__=='__main__':main()
