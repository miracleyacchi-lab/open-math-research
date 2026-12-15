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

def radial_null(A):
    # Exact blocked triangular solve with float64 matrix products of bounded
    # integer values, so every multiply/sum before integer conversion is exact.
    A=np.ascontiguousarray(A,dtype=np.int64).copy()%P
    r,n=A.shape
    k=0
    while k<r:
        z=min(r,k+40)
        for j in range(k,z):
            ids=np.flatnonzero(A[j:,j])
            if not ids.size:
                return None
            i=j+ids[0]
            if i>=z and j>k:
                A[i,z:]=(A[i,z:]-A[i,k:j]@A[k:j,z:])%P
                A[j,z:]=(A[j,z:]+A[j,k:j]@A[k:j,z:])%P
            A[[j,i]]=A[[i,j]]
            A[j,j+1:]=A[j,j+1:]*pow(int(A[j,j]),-1,P)%P
            A[j,j]=1
            C=A[j+1:,j].copy()
            A[j+1:,j+1:z]=(A[j+1:,j+1:z]-C[:,None]*A[j,j+1:z])%P
            A[j+1:z,z:]=(A[j+1:z,z:]-C[:z-j-1,None]*A[j,z:])%P
            # Leave elimination coefficients in A[j+1:,j] for the panel update.
        prod=(A[z:,k:z].astype(np.float64)@A[k:z,z:].astype(np.float64)).astype(np.int64)
        A[z:,z:]=(A[z:,z:]-prod)%P
        k=z
    B=A[:,r:].copy()
    for j in range(r-2,-1,-1):
        B[j]=(B[j]-A[j,j+1:r]@B[j+1:])%P
    return np.concatenate((-B.T%P,np.eye(n-r,dtype=np.int64)),axis=1)

def triangle(a,b,c,d,seed):
    R=np.random.default_rng(seed);L=a+b-2;E=L+d
    r=(a*b*c+L+c-1)//(L+c);h=r-c
    x=R.integers(0,8,size=(r,a));y=R.integers(0,8,size=(r,b))
    rad=(x[:,:,None]*y[:,None,:]).reshape(r,a*b)
    W=radial_null(rad)
    if W is None or np.any(rad@W.T%P):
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

from gates import literal_cases
import sys
seeds={"5,9,13":93420,"5,10,16":93456,"5,11,19":93492,"5,29,81":94148,"6,8,15":93611,"6,9,18":93647,"6,10,22":93684,"6,11,25":93720,"6,11,26":93721,"6,12,30":93758,"6,22,72":114067,"6,28,99":194040,"7,7,15":93800,"7,7,16":93801,"7,8,19":93837,"7,8,20":93838,"7,9,23":93874,"7,9,24":93875,"7,10,28":93912,"7,11,32":93949,"7,11,33":93950,"7,12,37":93987,"7,15,51":94100,"7,15,52":94101,"7,21,83":134204,"7,30,132":94676,"8,8,24":94064,"8,9,29":94102,"8,9,30":94103,"8,10,34":94140,"8,10,35":94141,"8,11,39":94178,"8,11,40":94179,"8,14,56":94294,"8,14,57":94295,"8,26,130":94764,"8,28,143":94843,"8,38,208":194923,"9,9,34":94329,"9,9,35":94330,"9,10,40":94368,"9,10,41":94369,"9,13,59":94486,"9,13,60":94487,"9,18,94":94686,"9,19,101":114663,"9,27,158":95047,"9,28,165":95087,"10,10,47":94597,"10,10,48":94598,"10,11,55":94638,"10,12,61":94677,"10,12,62":94678,"10,18,107":94921,"10,24,155":95167,"10,27,179":155101,"11,11,62":94867,"11,11,63":94868,"11,17,112":95115,"11,20,137":95239,"11,20,138":95240,"11,23,165":115303,"12,13,89":95182,"12,16,116":95308,"12,22,174":95564,"12,25,203":135566,"13,14,108":115393,"13,15,118":95499,"13,21,181":115697,"13,24,213":95891,"13,33,312":116224,"14,14,119":95689,"14,20,186":95954,"14,23,221":96088,"15,19,190":116084,"15,21,215":96238,"15,30,329":116586,"15,31,342":96695,"16,20,219":116368,"16,21,232":96477,"16,30,354":156707,"16,38,466":177020,"17,17,193":116465,"17,20,235":156480,"17,29,365":97096,"18,18,221":96811,"18,18,222":96812,"18,19,236":96859,"18,19,237":96860,"18,28,374":196979,"18,37,516":117670,"20,23,336":97535,"20,26,387":117622,"20,35,545":98140,"21,34,557":178089,"22,24,394":118007,"22,32,548":178236,"23,23,395":217882,"23,32,576":238297,"25,29,566":99073,"25,30,588":119065,"27,28,593":99511,"32,32,832":120929,"6,40,155":94807,"10,44,323":95995,"11,43,351":96212,"11,53,447":96638,"12,43,388":96471,"17,37,484":97479,"17,38,499":97527,"18,46,661":98175}
n, rows = literal_cases()
assert n==2556 and len(rows)==111 and len(seeds)==111
for a,b,c in rows:
    seed=seeds[f"{a},{b},{c}"]
    ans=triangle(a,b,c,9,seed)
    assert ans is not None, (a,b,c,seed)
    print(a,b,c,seed,*ans,flush=True)
print("END",len(rows))
