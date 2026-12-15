"""Exact actual-factor Gale witnesses over a prime."""
import numpy as np

P=1009
def rref(A):
    A=np.ascontiguousarray(A,dtype=np.int64).copy()%P
    piv=[]
    for j in range(A.shape[1]):
        k=len(piv)
        if k==A.shape[0]:
            break
        ids=np.flatnonzero(A[k:,j])
        if not ids.size:
            continue
        i=k+ids[0]
        A[[i,k]]=A[[k,i]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,P)%P
        col=A[:,j].copy()
        col[k]=0
        A[:,j:]=(A[:,j:]-col[:,None]*A[k,j:])%P
        piv.append(j)
    return A,piv

def null(A):
    R,piv=rref(A)
    n=R.shape[1]
    free=np.array(sorted(set(range(n))-set(piv)),dtype=int)
    out=np.zeros((len(free),n),dtype=np.int64)
    if len(free)>0:
        out[np.arange(len(free)),free]=1
        if piv:
            out[:,piv]=-R[:len(piv),free].T%P
    return out

def witness(a,b,c,d,seed):
    R=np.random.default_rng(seed)
    L=a+b-2
    r=(a*b*c+L+c-1)//(L+c)
    assert r==a*b-L-d
    x=R.integers(0,8,size=(r,a))
    y=R.integers(0,8,size=(r,b))
    z=R.integers(0,8,size=(r,c))
    G=null(z.T)
    W=null((x[:,:,None]*y[:,None,:]).reshape(r,a*b))
    if len(G)!=r-c or len(W)!=L+d:
        return None
    V=W.reshape(L+d,a,b)
    cols=[]
    for i in range(r):
        K=null(np.concatenate(((V@y[i]).T,(x[i]@V).T)))
        if len(K)!=d:
            return None
        cols.extend((K[:,:,None]*G[:,i]).reshape(d,-1)%P)
    rank=len(rref(np.array(cols))[1])
    return rank if rank==d*r else None

def run(d,bmax,bmin=5,exception=None):
    results=[]
    for a in range(5,bmax+1):
        for b in range(max(a,bmin),bmax+1):
            for c in range(b+1,(a-1)*(b-1)):
                L=a+b-2
                r=(a*b*c+L+c-1)//(L+c)
                if a*b-r-L!=d or (exception is not None and not exception(a,b,c)):
                    continue
                for i in range(50):
                    seed=43900+1000*a+50*b+c+12347*i
                    rank=witness(a,b,c,d,seed)
                    if rank is not None:
                        results.append((a,b,c,r,seed,rank,a*b*c))
                        break
                else:
                    raise AssertionError(("no complete witness",a,b,c))
    return results

def triangle(a,b,c,d,seed):
    R=np.random.default_rng(seed);L=a+b-2;E=L+d
    r=(a*b*c+L+c-1)//(L+c);h=r-c
    x=R.integers(0,8,size=(r,a));y=R.integers(0,8,size=(r,b))
    W=null((x[:,:,None]*y[:,None,:]).reshape(r,a*b))
    if len(W)!=E:
        return None
    V=W.reshape(E,a,b)
    K=[null(np.concatenate(((V@y[j]).T,(x[j]@V).T))) for j in range(r)]
    if any(len(Pn)!=d for Pn in K):
        return None
    m,s=divmod(E,d)
    f=max(0,r-h*m)
    # E-rank blocks contain m+1 assigned label normals in the first f rows.
    gr=[m+1]*f+[m]*(h-f)
    surplus=sum(gr)-r
    for i in range(h-1,-1,-1):
        remove=min(gr[i],surplus);gr[i]-=remove;surplus-=remove
    assert surplus==0 and sum(gr)==r
    source=[];ranks=[];receiver=[];index=0
    for i,g in enumerate(gr):
        groups=K[index:index+g];index+=g
        M=np.concatenate(groups) if g else np.zeros((0,E),dtype=np.int64)
        if i<f:
            Q=null(M.T)
            if len(Q)!=d-s:
                return None
            source.append(np.einsum('kgd,gde->kge',Q.reshape(d-s,g,d),np.array(groups))%P)
        else:
            Q=null(M)
            if len(Q)!=E-g*d:
                return None
            if len(Q):
                receiver.append(Q)
    if f:
        pieces=[]
        for Rec in receiver:
            rows=[]
            for Src in source:
                k,g,w=Src.shape
                coeff=R.integers(0,P,size=g)
                S=(Src.transpose(0,2,1)@coeff)%P
                rows.append(S@Rec.T%P)
            pieces.append(np.concatenate(rows).T)
        A=np.concatenate(pieces)
        rank=len(rref(A)[1])
        if rank!=f*(d-s):
            return None
    else:
        rank=0
    return r, f, rank

if __name__=="__main__":
    from gates import literal_cases
    _, rows = literal_cases()
    for a,b,c in rows:
        for k in range(10):
            seed=82000+222*a+33*b+c+19937*k
            ans=triangle(a,b,c,8,seed)
            if ans is not None:
                print(a,b,c,seed,*ans,flush=True)
                break
        else:
            raise AssertionError((a,b,c))
    print("END",len(rows))
