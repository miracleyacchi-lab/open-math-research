from pathlib import Path
import sys,importlib.util
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g49'),str(base/'../h3_g41'),str(base/'../h3_g39')]
import poolcheck as lib
np=lib.np;P=lib.P;rank=lib.rank;kernel=lib.kernel;inv=lib.inv
from collections import Counter

def actual_rows(Y,t,v,Q):
    return lib.raw(Y,t,v,Q)

def fixed(B,M,K,Kf,p,ell,seed):
    rng=np.random.default_rng(seed)
    for i in range(30):
        Pg=rng.integers(0,P,(K,B),dtype=np.int64);Ph=rng.integers(0,P,(B-M,B),dtype=np.int64)
        Pf=rng.integers(0,P,(Kf,B),dtype=np.int64)
        S=kernel(Ph);assert S.shape==(B,M)
        if rank(Pg@S%P)!=K or rank(Pf@S%P)!=Kf:continue
        assert rank(np.vstack((Pg,Pf[:1]))@S%P)==min(K+1,M)
        for j in range(10):
            G=rng.integers(0,P,(M,M),dtype=np.int64)
            if rank(G)!=M:continue
            Y=S@G%P
            gamma=(Pf@Y%P)[0]
            if min(gamma)==0:continue
            Y=Y*np.array([pow(int(x),P-2,P) for x in gamma])[None,:]%P
            assert not np.any(Ph@Y%P)
            A=Pg@Y%P;Q=Pf@Y%P
            assert rank(A@kernel(Q)%P)==min(M-Kf,K)
            t=np.arange(1,M+1,dtype=np.int64);v=rng.integers(0,P,M,dtype=np.int64)
            rows=actual_rows(np.vstack((A,np.zeros((Kf,M),dtype=np.int64))),t,v,[Q])
            if rows is None:continue
            z=rng.integers(0,P,(p,ell),dtype=np.int64)
            result=rank(lib.matrix(rows[:p],z))
            expected=min(p*min(M-Kf+1,K),K*ell)
            if M==K and M-Kf==1 and ell==2 and p==M and M%2:expected-=1
            if result==expected:return result
    raise AssertionError((B,M,K,Kf,p,ell,result,expected))

def reciprocal(B,M,K,ell,seed):
    rng=np.random.default_rng(seed)
    Kf=B-M;d=M-Kf;n=min(d+1,K)
    c=M*n;lam=c//K;assert ell>=lam
    use=(K*lam+n-1)//n
    # fix two source own maps, and target, before choosing any source basis;
    # full receivers are each other.
    for trial in range(15):
        P0=rng.integers(0,P,(Kf,B),dtype=np.int64);P1=rng.integers(0,P,(Kf,B),dtype=np.int64)
        Pg=rng.integers(0,P,(K,B),dtype=np.int64)
        out=[]
        for h,(Ph,Pf) in enumerate([(P0,P1),(P1,P0)]):
            S=kernel(Ph); assert S.shape==(B,M)
            G=rng.integers(0,P,(M,M),dtype=np.int64)
            if rank(G)!=M:break
            Y=S@G%P;gamma=(Pf@Y%P)[0]
            if min(gamma)==0:break
            Y=Y*np.array([pow(int(x),P-2,P) for x in gamma])[None,:]%P
            t=np.arange(1,M+1);v=rng.integers(0,P,M,dtype=np.int64)
            rows=actual_rows(np.vstack((Pg@Y%P,np.zeros((Kf,M),dtype=np.int64))),t,v,[Pf@Y%P])
            if rows is None:break
            if h==0:
                Z=np.zeros((use,ell),dtype=np.int64);Z[:,:lam]=rng.integers(0,P,(use,lam),dtype=np.int64)
                out.append(lib.matrix(rows[:use],Z))
                Z2=np.zeros((M-use,ell),dtype=np.int64);Z2[:,lam:]=rng.integers(0,P,(M-use,ell-lam),dtype=np.int64)
                if M>use:out.append(lib.matrix(rows[use:,:1],Z2))
            else:
                Z=np.zeros((M,ell),dtype=np.int64);Z[:,lam:]=rng.integers(0,P,(M,ell-lam),dtype=np.int64)
                out.append(lib.matrix(rows,Z))
        else:
            rr=rank(np.vstack(out));expected=K*lam+min(K*(ell-lam),c+M-use)
            if rr==expected:return rr,expected,lam,M-use
    raise AssertionError((B,M,K,ell,rr,expected))

if __name__=='__main__':
    count=Counter();rng=np.random.default_rng(5001)
    for _ in range(180):
        M=int(rng.integers(4,13));K=int(rng.integers(2,M+1));Kf=int(rng.integers(1,M+1));B=M+Kf
        d=M-Kf;p=int(rng.integers(1,M+1));ell=int(rng.integers(1,12));n=min(d+1,K)
        if ell<p and 1< n <K:
            mm=min(p,(K*ell+n-1)//n)
            widths=[(min(j+mm,K*ell)-1)//ell-j//ell+1 for j in range(0,min(n*mm,K*ell),mm)]
            if sum(widths)>M:continue
        res=fixed(B,M,K,Kf,p,ell,int(rng.integers(1,1000000)))
        count['fixed subset']+=1
    for M in range(3,20):
        v=fixed(2*M-1,M,M,M-1,M,2,5000+M)
        print('square local odd/even',M,v,'expected',2*M-(M%2),flush=True)
        count['skew cases']+=1
    for B,M,K,ell in [(12,7,5,8),(12,7,5,9),(13,7,6,4),(13,7,6,5),(15,8,7,5),(16,9,7,8),(19,10,9,4)]:
        ret=reciprocal(B,M,K,ell,5008+B+ell)
        print('reciprocal',B,M,K,ell,ret,flush=True);count['reciprocal']+=1
    print('PASS',count,flush=True)
