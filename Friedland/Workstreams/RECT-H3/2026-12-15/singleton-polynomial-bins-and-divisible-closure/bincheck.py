import sys,importlib.util
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g41'),str(base/'../h3_g39'),str(base)]
sp=importlib.util.spec_from_file_location('g41',base/'../h3_g41/check.py');lib=importlib.util.module_from_spec(sp);sp.loader.exec_module(lib)
np=lib.np;P=lib.P;kernel=lib.kernel;rank=lib.rank;inv=lib.inv;rank_reduce=lib.rank_reduce
from gate import bins
from collections import Counter
def ppow(t,e):return np.array([pow(int(x),e,P) for x in t],dtype=np.int64)
def monic(t):
    M=len(t);H=np.array([1],dtype=np.int64)
    for x in t:H=np.concatenate((-int(x)*H,[0]))+np.concatenate(([0],H));H%=P
    Pcoef=np.zeros((M,M),dtype=np.int64)
    for s in range(M):Pcoef[s,:s+1]=H[M-s:]
    V=Pcoef@np.stack([ppow(t,e) for e in range(M)])%P
    return Pcoef,V

def spec(M,K,l,d,rng):
    bb=bins(M,K,l,d)
    if bb is None or sum(map(len,bb))>M:return
    ordinary=bb[0];der=sorted(bb[1:],key=len,reverse=True);u=len(der[0])
    assert len(der)<=d and sum(map(len,bb))<=M
    t=rng.choice(np.arange(1,P),M,replace=False);Pcoef,V=monic(t);Vi=inv(V)
    z=rng.integers(0,P,(M,l),dtype=np.int64)
    # coefficient matrix of target polynomial in the P_s basis
    G=np.zeros((K,M),dtype=np.int64);oc=len(ordinary)
    E=np.eye(K,dtype=np.int64)
    G[:,:oc]=E[:,ordinary]@inv(Pcoef[:oc,:oc])%P
    end=oc;marks=[]
    for b in der:
        G[:,end:end+len(b)]=E[:,b]
        end+=len(b);marks.append(end-1)
    assert len(marks)==len(der) and min(marks)>=u
    unused=[k for k in range(1,M) if k not in marks]
    allmarks=marks+unused[:d-len(marks)]
    Q=V[[k for k in range(1,M) if k not in allmarks]]
    W=Vi[:,allmarks]
    assert np.all(W.sum(axis=0)%P==0) and not np.any(Q@W%P)
    # actual full matrix at every eval; source Y=I, one whole full quotient (1,Q)
    F=np.vstack((np.ones((1,M),dtype=np.int64),Q))
    assert rank(F)==M-d
    v=ppow(t,u);dd=np.empty((M,M),dtype=np.int64)
    for i in range(M):
        for j in range(M):
            dd[i,j]=(int(v[j]-v[i])*pow(int(t[j]-t[i])%P,-1,P))%P if i!=j else u*pow(int(t[i]),u-1,P)%P
    # exact moment identity for all active markers and powers up to u-1
    for a in marks:
        w=Vi[:,a]
        for j in range(u):
            expr=V@(ppow(t,j)*w%P)%P
            goal=np.zeros(M,dtype=np.int64);goal[a-j]=1
            assert np.array_equal(expr,goal),(M,K,l,d,a,j)
    # directly verify the full quotient and actual row combinations, then bin rank
    expected=[]
    for b in bb:
        # row polynomial coefficients in column order
        for i in range(M):expected.append(np.outer(E[:,b]@np.array([pow(int(t[i]),e,P) for e in range(len(b))],dtype=np.int64)%P,z[i]).ravel()%P)
    target=min(M*(d+1),K*l);rr=rank(expected)
    if rr!=target:return False
    for ep in (7,11,19,37,71):
        G2=G.copy();s=oc
        for k,b in enumerate(der):
            G2[:,s:s+len(b)]=G2[:,s:s+len(b)]*pow(ep,len(der)-k,P)%P;s+=len(b)
        Y=G2@V%P;rows=[]
        for i in range(M):
            ids=[k for k in range(M) if k!=i]
            H=(Q[:,ids]-Q[:,i,None])%P
            assert rank(H)==M-d-1
            # Actual row (x_j-x_i) times w_j/(t_j-t_i), restored ordinary diagonal.
            for k in range(d):
                w=W[:,k]
                assert np.all((F[:,ids]@w[ids]+w[i]*F[:,i])%P==0)
                actual=(Y[:,ids]@(w[ids]*dd[i,ids]%P)+Y[:,i]*int(w[i]*dd[i,i]%P))%P
                algebra=G2@(V@(w*dd[i]%P)%P)%P
                assert np.array_equal(actual,algebra)
                rows.append(np.outer(actual,z[i]).ravel()%P)
            rows.append(np.outer(Y[:,i],z[i]).ravel()%P)
        if rank(rows)==target:return True
    return False

if __name__=='__main__':
    rng=np.random.default_rng(4903);co=Counter()
    for _ in range(850):
        M=int(rng.integers(3,38));K=int(rng.integers(3,min(M+1,20)));d=int(rng.integers(1,min(K-1,M)));l=int(rng.integers(1,M))
        b=bins(M,K,l,d)
        if b is None or sum(map(len,b))>M:continue
        ok=False
        for j in range(10):
            ans=spec(M,K,l,d,rng)
            if ans:ok=True;break
        assert ok,(M,K,l,d,b)
        co['rank']+=1;co['underfull']+=M*(d+1)<K*l;co['overfull']+=M*(d+1)>=K*l;co['fractional cut']+=any(set(b[i])&set(b[i+1]) for i in range(len(b)-1));co['tight position']+=sum(map(len,b))==M;co['retried']+=j
    print('PASS',co,flush=True)
