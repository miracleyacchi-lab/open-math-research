import sys
sys.path.insert(0,'../h3_g39')
sys.path.insert(0,'../multi-donor-chunks-and-full-windows')
from local import kernel,quotient
from literal import rank_reduce,P,verify
import numpy as np,json
from pathlib import Path
from collections import Counter

def data(n):
    A,B,C=8,2*n,6*n+19
    M=[3*n+1]+[3*n]*3
    F=[{(h-1)%4} for h in range(4)];p=[(h+1)%4 for h in range(4)]
    return A,B,C,M,F,p

def graph_rank(A,B,C,M,F,p,seed,emit=False):
    rng=np.random.default_rng(seed);s=len(M);K=[2*B-m for m in M];D=[m-B for m in M]
    Y=[rng.integers(P,size=(B,m),dtype=np.int64) for m in M]
    ts=[np.arange(1,m+1) for m in M]
    Z=[rng.integers(P,size=(m,C),dtype=np.int64) for m in M]
    V=[rng.integers(P,size=(m,2),dtype=np.int64) for m in M]
    Q=[];W=[];Qm=[];J=[]
    for h in range(s):
        Qh=kernel(np.concatenate((Y[h].T,ts[h][:,None]*Y[h].T%P),axis=1))
        if Qh.shape!=(2*B,K[h]):return
        Q.append((Qh[:B].T,Qh[B:].T));W.append(kernel(Y[h]))
        if W[-1].shape!=(M[h],D[h]):return
        Qm.append(Y[h]@(ts[h][:,None]*W[h]%P)%P)
    for h in range(s):
        jh=[];f=sum(K[g]-2 for g in F[h]);assert f<=D[h]
        for i in range(M[h]):
            chunks=[]
            for g in F[h]:
                p1,p2=Q[g];ors=np.stack((p1@Y[h][:,i]%P,p2@Y[h][:,i]%P));U=kernel(ors)
                if U.shape!=(K[g],K[g]-2):return
                chunks.append(Qm[h].T@p1.T@U%P)
            H=np.concatenate(chunks,axis=1) if chunks else np.zeros((D[h],0),dtype=np.int64)
            Ji=kernel(H.T)
            if Ji.shape!=(D[h],D[h]-f):return
            jh.append(Ji)
        J.append(jh)
    ranks=[]
    for g in range(s):
        fs=[h for h in range(s) if g in F[h]];ps=[h for h in range(s) if p[h]==g]
        excluded=set(f for h in ps for f in F[h])-set(fs+ps+[g]);free=[h for h in range(s) if h not in fs+ps+[g]]
        S=kernel(np.concatenate([Z[g]]+[Z[h] for h in fs],axis=0));l=S.shape[1]
        if l!=max(0,C-M[g]-sum(M[h] for h in fs)):return
        if l==0:ranks.append((g,0,0,0));continue
        p1,p2=Q[g];rows=[];old=[]
        for h in ps+free:
            for i in range(M[h]):
                z=Z[h][i]@S%P
                orows=[p1@Y[h][:,i]%P,p2@Y[h][:,i]%P]
                if h in ps:
                    coeff=np.zeros((M[h],2),dtype=np.int64)
                    for j in range(M[h]):
                        if i!=j:coeff[j]=(V[h][j]-V[h][i])*pow(int(ts[h][j]-ts[h][i])%P,-1,P)%P
                    base=(p1@(Y[h]@(coeff[:,0,None]*W[h]%P)%P)+p2@(Y[h]@(coeff[:,1,None]*W[h]%P)%P))%P
                    orows+=list((base@J[h][i]%P).T)
                new=[np.outer(v,z).ravel()%P for v in orows]
                rows+=new
                if h not in excluded:old+=new
        r=rank_reduce(rows)[0];r0=rank_reduce(old)[0]
        if r!=K[g]*l:return
        ranks.append((g,r,r0,K[g]*l))
    if emit:
        owners=[]
        for h in range(s):
            for i in range(M[h]):
                x=np.zeros(A,dtype=np.int64);x[2*h:2*h+2]=[1,ts[h][i]]
                for g in F[h]:x[2*g]=(ts[h][i]**2*17)%P
                if p[h] is not None:x[2*p[h]:2*p[h]+2]=17*23*V[h][i]%P
                owners.append([x.tolist(),Y[h][:,i].tolist(),Z[h][i].tolist()])
        return ranks,{'shape':[A,B,C],'owners':owners}
    return ranks

def test_arithmetic():
    for n in range(6,100006):
        A,B,C,M,F,p=data(n);L=A+B-2;R=(A*B*C+L+C-1)//(L+C)
        assert R==sum(M)==12*n+1 and A<=B<C<(A-1)*(B-1) and C>L
        E=A*B-R;assert L<E<2*(L-1)
        K=[2*B-v for v in M];D=[v-B for v in M];rem=[D[h]-sum(K[f]-2 for f in F[h]) for h in range(4)]
        assert min(rem)>=0
        for g in range(4):
            fs=[h for h in range(4) if g in F[h]];j=p.index(g);l=C-M[g]-sum(M[h] for h in fs);N=R-M[g]-sum(M[h] for h in fs)-M[j]
            assert M[j]*min(rem[j]+2,K[g])+2*N>=K[g]*l
            assert R-C>=(K[g]-1)//2
            for f in F[j]-set(fs+[g,j]):assert 2*B-(B+D[f]-1)//D[f]>2*(K[g]-2)
    print('100000 family arithmetic regressions PASS',flush=True)
    co=0
    for B in range(5,1001):
        for D in range(B-1):
            for df in (D,D+1):
                for dh in (D,D+1):
                    for dg in (D,D+1):
                        if min(B-df,B-dg,B-dh)<2 or B-df-2>dh:continue
                        assert df>0 and 2*B-(B+df-1)//df>2*(B-dg-2)
                        co+=1
    print('unconditional full-edge recovery arithmetic',co,'PASS',flush=True)

def test_pencil():
    rng=np.random.default_rng(20261215);co=Counter();retry=0
    # Includes examples outside d>=K-1, including non-graph applications of §1.
    for B in range(4,25):
        for d in range(1,B):
            for K in range(2,B+1):
                if 2*B-(B+d-1)//d<=2*(K-2):continue
                # Actual ownership quotient for each group.
                try:pf=quotient(B,B+d,rng);pg=quotient(B,2*B-K,rng)
                except AssertionError:retry+=1;continue
                us=[kernel((pf[0]+t*pf[1])%P) for t in range(1,(B+d-1)//d+1)]
                if any(u.shape[1]!=d for u in us) or rank_reduce(np.concatenate(us,axis=1))[0]!=B:retry+=1;continue
                # Exact quadratic evaluations (basis vectors and their pairwise sums).
                for it in range(5):
                    w=rng.integers(P,size=(2,K),dtype=np.int64)
                    if rank_reduce(w)[0]!=2:co['nongeneric W rank']+=1;continue
                    good=False
                    for U in us:
                        a=w@pg[0]@U%P;b=w@pg[1]@U%P
                        c=(np.outer(a[0],b[1])-np.outer(a[1],b[0]))%P
                        if np.any((c+c.T)%P):good=True;break
                    if not good:
                        # The incidence theorem is generic, so modular nongeneric samples
                        # are possible; record, never hide, any such samples.
                        co['nongeneric W/pencil']+=1
                    else:co['good']+=1;co['good with d<K-1']+=int(d<K-1)
    print('pencil conditional pair tests',dict(co),'nongeneric kernel configurations skipped',retry,flush=True)

if __name__=='__main__':
    test_arithmetic();test_pencil()
    witnesses=[]
    for n in (6,7,8,10,12,16,20,25):
        for seed in range(20261215+n,20261215+n+10):
            res=graph_rank(*data(n),seed,emit=n in (6,8))
            if res:break
        assert res,(n,seed)
        ranks=res[0] if n in (6,8) else res
        if n in (6,8):witnesses.append(res[1])
        assert any(r0<need for _,r,r0,need in ranks)
        print('normalized actual graph',n,'seed',seed,'(target,new,old,required)',ranks,flush=True)
    Path(__file__).with_name('literal.json').write_text(json.dumps(witnesses,separators=(',',':')))
    for w in witnesses:verify(w)
    print('PASS')
