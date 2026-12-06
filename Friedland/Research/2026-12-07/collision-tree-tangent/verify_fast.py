import numpy as np
from verify import rank,setup,groups,tensor_J,actual_y

def null(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p
    n,m=A.shape; piv=[];i=0
    for j in range(m):
        ix=np.flatnonzero(A[i:,j])
        if not len(ix):continue
        k=i+int(ix[0]);A[[i,k]]=A[[k,i]]
        A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        factors=A[:,j].copy();factors[i]=0
        A[:,j:]=(A[:,j:]-factors[:,None]*A[i,None,j:])%p
        piv.append(j);i+=1
        if i==n:break
    free=[j for j in range(m) if j not in piv]
    out=np.zeros((m,len(free)),dtype=np.int64)
    out[free,np.arange(len(free))]=1
    out[piv,:]=-A[:i,free]%p
    assert not np.any(np.array(A,dtype=np.int64)@out%p)
    return out

def run(a,b,c,ms,mode,p,literal=False):
    r=sum(ms);gs,owner,E=setup(ms,mode)
    assert r==(a*b*c+a+b+c-3)//(a+b+c-2)
    rng=np.random.default_rng(20261207+a*100+b+c+p)
    X=rng.integers(0,p,size=(r,a));Z=rng.integers(0,p,size=(r,c))
    ranks=[];pred=[]
    for j in range(b):
        Q=null(X[gs[j]],p);T=null(Z[gs[j]],p)
        xx=X@Q%p;zz=Z@T%p
        q,s=xx.shape[1],zz.shape[1];assert (q,s)==(a-ms[j],c-ms[j])
        rows=[];active=[]
        for i in range(r):
            if owner[i]==j:continue
            rows.append(np.outer(xx[i],zz[i]).ravel())
            if E[j][i]:active.append(i)
            for l in E[j][i]:rows.append(np.outer(xx[l],zz[i]).ravel())
        assert len(active)<=s
        assert all(owner[i]!=j for i in active)
        cap=r-ms[j]-len(active)+sum(min(q,len(E[j][i])+1) for i in active)
        want=min(q*s,cap);got=rank(np.array(rows).reshape(len(rows),q*s),p)
        assert got==want,(a,b,c,ms,mode,p,j,got,want)
        ranks.append(got);pred.append(q*s-got)
    lit=None
    if literal:
        Y=actual_y(gs,p,1,mode);lit=rank(tensor_J(X,Y,Z,p),p)
        assert a*b*c-lit<=sum(pred)
    print('PASS',a,b,c,'r',r,'sizes',ms,'mode',mode,'p',p,'columns',len(ranks),'limit-corank',sum(pred),'full rank',lit,flush=True)

if __name__=='__main__':
    for p in [1009,1013]:
        run(13,17,44,[8]*17,'two',p)
        run(5,6,8,[2,3]*3,'one',p,True)
        run(7,8,10,[3]*7+[4],'one',p,True)
        run(7,7,16,[4]*7,'two',p,True)
