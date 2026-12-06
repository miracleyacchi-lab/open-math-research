import numpy as np
from verify import rank,setup,tensor_J,actual_y
from verify_fast import null

def case(a,b,c,m,mode,p,eps=1):
    ms=[m]*b;r=sum(ms);gs,owner,E=setup(ms,mode)
    rng=np.random.default_rng(20261207+a*100+b+c+p)
    X=rng.integers(0,p,size=(r,a));Z=rng.integers(0,p,size=(r,c))
    deficit=0
    for j in range(b):
        Q=null(X[gs[j]],p);T=null(Z[gs[j]],p);xx=X@Q%p;zz=Z@T%p
        q,s=xx.shape[1],zz.shape[1];active=[i for i in range(r) if E[j][i]]
        assert len(active)<=s
        rows=[np.outer(xx[l],zz[i]).ravel() for i in range(r) if owner[i]!=j for l in [i]+list(E[j][i])]
        pred=min(q*s,r-m-len(active)+sum(min(q,1+len(E[j][i])) for i in active))
        got=rank(np.array(rows).reshape(len(rows),q*s),p);assert got==pred
        deficit+=q*s-got
    actual=a*b*c-rank(tensor_J(X,actual_y(gs,p,eps,mode),Z,p),p)
    lower=max(0,a*b*c-r*(a+b+c-2))
    assert lower<=actual<=deficit
    print('PASS',a,b,c,'r',r,'mode',mode,'p',p,'lower',lower,'limit',deficit,'actual',actual,flush=True)
    if m<=a-m and c>=2*m or m<=2*(a-m-1) and c>=3*m:assert deficit==lower==actual

if __name__=='__main__':
    for p in [1009,1013]:
        for args in [(6,7,12,3,'one'),(6,7,10,3,'one'),(7,7,17,4,'two'),(7,7,15,4,'two'),(5,5,12,3,'two'),(5,7,15,3,'two'),(8,8,28,5,'two')]:
            case(*args,p)
