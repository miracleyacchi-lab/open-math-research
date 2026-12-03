"""Exact checks for hierarchical cross-transfer and relay theorem."""
import numpy as np
from numba import njit
from transfer import allocation,trees_for,edges

@njit(cache=True)
def elim(M,p,inv):
    nr,nc=M.shape;r=0
    for j in range(nc):
        if r==nr:break
        k=r
        while k<nr and M[k,j]==0:k+=1
        if k==nr:continue
        if k!=r:
            for l in range(j,nc):M[k,l],M[r,l]=M[r,l],M[k,l]
        v=inv[M[r,j]]
        for l in range(j,nc):M[r,l]=M[r,l]*v%p
        for i in range(r+1,nr):
            v=M[i,j]
            if v:
                for l in range(j,nc):M[i,l]=(M[i,l]-v*M[r,l])%p
        r+=1
    return r

def rank(M,p):
    return int(elim(np.ascontiguousarray(M,dtype=np.int64)%p,p,np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)))

def nullspace(M,p):
    M=np.array(M,dtype=np.int64,copy=True)%p;nr,nc=M.shape;rs=[];i=0
    for j in range(nc):
        cand=np.flatnonzero(M[i:,j]);
        if not len(cand):continue
        k=i+int(cand[0]);M[[i,k]]=M[[k,i]];M[i]=M[i]*pow(int(M[i,j]),-1,p)%p
        v=M[:,j].copy();v[i]=0;M=(M-v[:,None]*M[i])%p
        rs.append(j);i+=1
        if i==nr:break
    fs=[j for j in range(nc) if j not in rs];B=np.zeros((nc,len(fs)),np.int64)
    B[fs,np.arange(len(fs))]=1;B[rs,:]=-M[:i,fs]%p
    return B

def polynomial_factors(sizes,route):
    G,trees=trees_for(sizes,route);r=sum(sizes);c=len(G);Z=np.zeros((r,max(sizes)+1,c),np.int64);cross=[]
    def descend(t,g,path,depth):
        if isinstance(t,int):
            Z[t,0,g]=1
            for k,h in path:Z[t,k,h]+=1
        else:
            h,l,r=t;descend(l,g,path,depth+1);descend(r,g,path+[(depth,h)],depth+1)
    for g,t in enumerate(trees):
        descend(t,g,[],1);labs,es=edges(t);assert sorted(labs)==G[g]
        for i,j,h in es:
            diff=Z[i]-Z[j];lead=np.flatnonzero(np.any(diff!=0,axis=1))[0]
            assert lead>0 and diff[lead,h]==-1 and np.count_nonzero(diff[lead])==1
            cross.extend([(i,j,h),(j,i,h)])
    return G,Z,cross

def limit_matrix(X,Y,G,cross,h,p):
    r,a=X.shape;b=Y.shape[1];P=(X[:,:,None]*Y[:,None,:]).reshape(r,a*b)
    rows=[P]
    for i in G[h]:
        rows.append(np.kron(X[i],np.eye(b,dtype=np.int64)));rows.append(np.kron(np.eye(a,dtype=np.int64),Y[i]))
    pairs=[(i,j) for i,j,k in cross if k==h]
    if pairs:rows.append(np.array([(X[i,:,None]*Y[j,None,:]).ravel() for i,j in pairs]))
    return np.vstack(rows)%p

def jac(X,Y,Z,p):
    r,a=X.shape;b=Y.shape[1];c=Z.shape[1];D=a+b+c;J=np.zeros((a,b,c,r*D),np.int64)
    for t,(x,y,z) in enumerate(zip(X,Y,Z)):
        o=t*D
        for i in range(a):J[i,:,:,o+i]=y[:,None]*z[None,:]%p
        for j in range(b):J[:,j,:,o+a+j]=x[:,None]*z[None,:]%p
        for k in range(c):J[:,:,k,o+a+b+k]=x[:,None]*y[None,:]%p
    return J.reshape(a*b*c,r*D)

def compressed_actual_rank(X,Y,Z,p):
    r,a=X.shape;b=Y.shape[1];c=Z.shape[1];P=(X[:,:,None]*Y[:,None,:]).reshape(r,a*b)%p
    B=nullspace(P,p);d=B.shape[1];assert np.all(P@B%p==0)
    rows=[]
    for x,y,z in zip(X,Y,Z):
        M=np.vstack([np.kron(np.eye(a,dtype=np.int64),y),np.kron(x,np.eye(b,dtype=np.int64))])@B%p
        rows.append((z[None,:,None]*M[:,None,:]).reshape(a+b,c*d)%p)
    return (a*b-d)*c+rank(np.vstack(rows),p)

def verify(a,b,c,r,p,seed,method):
    sizes,route,stats=allocation(a,b,c,r);G,Zpol,cross=polynomial_factors(sizes,route)
    rng=np.random.default_rng(seed)
    for attempt in range(4):
        X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
        ranks=[rank(limit_matrix(X,Y,G,cross,h,p),p) for h in range(c)]
        if min(ranks)==a*b:break
    else:raise AssertionError(('limit rank',a,b,c,r,p,ranks))
    if method!='limit':
        for eps in (2,3,5,7,11):
            powers=np.array([pow(eps,k,p) for k in range(Zpol.shape[1])],np.int64)
            Z=np.einsum('k,tkc->tc',powers,Zpol)%p
            if method=='direct':
                J=jac(X,Y,Z,p);rk=rank(J,p);D=a+b+c
                for i,j,h in cross:
                    lhs=(J[:,i*D+a:i*D+a+b]@Y[j]-J[:,j*D:j*D+a]@X[i])%p
                    rhs=(X[i,:,None,None]*Y[j,None,:,None]*(Z[i]-Z[j])[None,None,:]).ravel()%p
                    assert np.array_equal(lhs,rhs)
            else:rk=compressed_actual_rank(X,Y,Z,p)
            if rk==a*b*c:break
        else:raise AssertionError(('actual rank',a,b,c,r,p,rk))
        print(f'{method.upper()} {a}x{b}x{c} r={r} p={p} actual_rank={rk}/{a*b*c} epsilon={eps} slices={c} cross={len(cross)} relay={stats["relay_max"]} attempt={attempt+1}',flush=True)
    else:
        print(f'LIMIT {a}x{b}x{c} r={r} p={p} all_{c}_slice_ranks={a*b}/{a*b} cross={len(cross)} relay={stats["relay_max"]} attempt={attempt+1}',flush=True)

if __name__=='__main__':
    cases=[(6,9,9,23,'direct'),(8,11,8,29,'direct'),(8,10,13,36,'direct'),(8,14,12,42,'direct'),(8,16,23,66,'compressed'),(12,16,26,96,'compressed'),(14,26,38,182,'limit')]
    for p in (1009,1013):
        for i,(a,b,c,r,method) in enumerate(cases):verify(a,b,c,r,p,47000+i,method)
    print('ALL_F047_EXECUTED_CHECKS_PASSED')
