"""Independent exact strip solve, tied-core and literal check on same epsilon curve."""
import numpy as np
from quota import plan,components,core_intercepts
from pathlib import Path


def rank(A,p):
    A=np.asarray(A,dtype=np.int64).copy()%p;r=0
    for j in range(A.shape[1]):
        if r==len(A):break
        ids=np.flatnonzero(A[r:,j])
        if not len(ids):continue
        q=r+ids[0];A[[r,q]]=A[[q,r]];A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        if r+1<len(A):A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,j:])%p
        r+=1
    return r


def solve(A,B,p):
    n=len(A);M=np.concatenate((A,B),axis=1).astype(np.int64)%p
    for j in range(n):
        ids=np.flatnonzero(M[j:,j])
        if not len(ids):raise ArithmeticError('singular strip or head matrix')
        q=j+ids[0];M[[j,q]]=M[[q,j]];M[j]=M[j]*pow(int(M[j,j]),-1,p)%p
        coeff=M[:,j].copy();coeff[j]=0;M=(M-coeff[:,None]*M[j])%p
    return M[:,n:]


def intercepts(counts):
    k=sum(counts);s=len(counts);b=[None]*s;prev=None;l=0
    for i,n in enumerate(counts):
        if not n:continue
        b[i]=0 if prev is None else b[prev]+(i-prev)*(2*l-1)
        prev=i;l+=n
    for i in range(s):
        if b[i] is None:b[i]=max(v for v in b if v is not None)+2*s*k+1
    own=[min(range(s),key=lambda i:b[i]-2*i*l) for l in range(k)]
    assert [own.count(i) for i in range(s)]==counts
    return np.array(b),own


def case(s):
    if s==4:
        k=2;d=3;m=15
        schedule=[(j,3,{0:1,2:1} if t==0 else {1:1,3:1}) for j in range(2) for t in range(2)]
    elif s==5:
        k=3;d=4;m=28
        schedule=[(j,2,{0:1,2:1,4:1}) for j in range(2) for _ in range(3)]
        schedule += [(j,3,{1:1,3:1,4:1}) for j in range(2) for _ in range(2)]
    else:
        assert s==8;k=4;d=7;m,_,_,_,packing=plan(s,k,True)
        schedule=[(j,B,slot) for j,B,slots in packing for slot in slots]
    return d,k,m,schedule


def evaluate(s,p,trial):
    d,k,m,schedule=case(s);W=m-d;N=d*d;n=2*N;C=components(s,k);r=s*W+k
    assert r==(s*m*m+m+d-1)//(m+d) and sum(B for _,B,_ in schedule)==W
    rng=np.random.default_rng(930000+s*1000+p+trial*100000)
    Y=rng.integers(0,p,(k,d));Z=rng.integers(0,p,(k,d));lam=rng.integers(3,p,(s,k));eye=np.eye(d,dtype=np.int64)
    assert rank(Y,p)==k and rank(Z,p)==k
    bc=np.array(core_intercepts(C));ex=bc[:,None]-2*np.arange(s)[:,None]*np.arange(k)[None,:];ex-=ex.min()
    eps={1009:11,1013:3}[p]
    amp=np.array([[pow(eps,int(t),p) for t in row] for row in ex],dtype=np.int64)
    limit=[];actual=[];factors=[];used=[set() for _ in range(s)];offset=0
    def embed(i,v):
        o=np.zeros(s*n,dtype=np.int64);o[i*n:(i+1)*n]=v;return o
    for l in range(k):
        uv=np.outer(Y[l],Z[l]).ravel()
        for i in range(s):
            for c in range(2):
                z=np.zeros(n,dtype=np.int64);z[c*N:(c+1)*N]=uv;row=embed(i,z);limit.append(row);actual.append(row)
        for e in eye:
            for uv in (np.outer(e,Z[l]).ravel(),np.outer(Y[l],e).ravel()):
                lim=np.zeros(s*n,dtype=np.int64);act=lim.copy()
                for i in range(s):
                    z=np.r_[uv,lam[i,l]*uv]%p
                    if i in C[l]:lim[i*n:(i+1)*n]=z
                    act[i*n:(i+1)*n]=amp[i,l]*z%p
                assert tuple(np.flatnonzero(ex[:,l]==ex[:,l].min()))==C[l]
                limit.append(lim);actual.append(act)
    for j,B,counts in schedule:
        theta=j+1;cs=[counts.get(i,0) for i in range(s)];assert sum(cs)==k and max(cs)<=d//2
        assert all(sum(cs[i]>0 for i in c)<=1 for c in C)
        bb,owner=intercepts(cs);qbase=bc-bb;D=int(ex.max()-qbase.min()+1);kap=np.arange(1,B+1)
        for bump in range(p-1):
            q=qbase+D+bump
            scale=np.array([pow(eps,int(t),p) for t in q],dtype=np.int64)
            tau=(theta+scale[:,None]*kap)%p
            if all(len(set(tau[i]))==B and not(set(tau[i])&used[i]) for i in range(s)):break
        else:raise ArithmeticError('no actual slope separation')
        for i in range(s):used[i].update(tau[i])
        for l,i in enumerate(owner):assert ex[i,l]-q[i]<min(ex[ii,l]-q[ii] for ii in range(s) if ii!=i)
        P=rng.integers(0,p,(s,B,B));ZH=rng.integers(0,p,(s,B,B));U=rng.integers(0,p,(s,B,d));V=rng.integers(0,p,(s,B,d))
        BL=np.eye(B,dtype=np.int64);Pinv=np.stack([solve(mat,BL,p) for mat in P]);Zinv=np.stack([solve(mat,BL,p) for mat in ZH]);mapsL=[];mapsA=[]
        for i in range(s):
            coeff=[];rhsL=[];rhsA=[]
            for ii in range(s):
                if ii==i:continue
                for t in range(B):
                    aa=Pinv[i]@P[ii,:,t]%p;bbv=Zinv[i]@ZH[ii,:,t]%p
                    u=(U[ii,t]-aa@U[i])%p;v=(V[ii,t]-bbv@V[i])%p;uv=np.outer(u,v).ravel()%p
                    row=np.r_[np.outer(aa,v).ravel(),np.outer(bbv,u).ravel()];rowK=np.r_[np.outer(aa*kap,v).ravel(),np.outer(bbv*kap,u).ravel()]
                    coeff.extend((-rowK,row));rhsL.extend((-np.r_[uv,theta*uv],np.zeros(n,dtype=np.int64)))
                    rhsA.extend((-np.r_[uv,theta*uv],-np.r_[np.zeros(N,dtype=np.int64),scale[i]*uv]))
            mat=np.array(coeff);sol=solve(mat,np.c_[rhsL,rhsA],p);mapsL.append(sol[:,:n]);mapsA.append(sol[:,n:])
            for t in range(B):
                xx=np.zeros(2*s,dtype=np.int64);xx[2*i:2*i+2]=[1,tau[i,t]]
                yy=np.zeros(m,dtype=np.int64);zz=yy.copy();yy[offset:offset+B]=P[i,:,t];zz[offset:offset+B]=ZH[i,:,t];yy[W:]=U[i,t];zz[W:]=V[i,t];factors.append((xx,yy,zz))
        for l,iown in enumerate(owner):
            for t in range(B):
                for direction in (0,1):
                    outL=np.zeros(s*n,dtype=np.int64);outA=outL.copy()
                    for i in range(s):
                        aa=Pinv[i][:,t] if direction==0 else Zinv[i][:,t]
                        core=Z[l] if direction==0 else Y[l]
                        off=0 if direction==0 else B*d
                        sl=slice(off,off+B*d)
                        pole=np.outer(aa,core).ravel()
                        if i==iown:outL[i*n:(i+1)*n]=(pole@mapsL[i][sl])%p
                        actualpole=np.outer(aa*(lam[i,l]-tau[i]),core).ravel()%p
                        diff=aa@(U[i] if direction==0 else V[i])%p
                        ev=np.outer(diff,core).ravel() if direction==0 else np.outer(core,diff).ravel()
                        val=(actualpole@mapsA[i][sl]*pow(int(scale[i]),-1,p)-np.r_[ev,lam[i,l]*ev])%p
                        outA[i*n:(i+1)*n]=amp[i,l]*val%p
                    limit.append(outL);actual.append(outA)
        offset+=B
    assert offset==W
    for l in range(k):
        xx=np.empty(2*s,dtype=np.int64);xx[::2]=amp[:,l];xx[1::2]=amp[:,l]*lam[:,l]%p
        yy=np.zeros(m,dtype=np.int64);zz=yy.copy();yy[W:]=Y[l];zz[W:]=Z[l];factors.append((xx,yy,zz))
    L=rank(limit,p);A=rank(actual,p)
    print('shared actual',s,k,m,p,'core_columns',s*n,'limit_rank',L,'actual_rank',A,'trial',trial,flush=True)
    assert L==A==s*n
    if s==4:
        path=Path(__file__).resolve().parent/f'literal_s4_{p}.txt'
        path.write_text(f'{2*s} {m} {r} {p}\n'+''.join(' '.join(map(str,np.concatenate(f)))+'\n' for f in factors))
    return


if __name__=='__main__':
    import sys
    for p in (1009,1013):
        for s in (4,5,8):
            if len(sys.argv)>1 and s!=int(sys.argv[1]):continue
            for trial in range(5):
                try:evaluate(s,p,trial);break
                except (ArithmeticError,AssertionError) as e:print('retry',s,p,trial,repr(e),flush=True)
            else:raise RuntimeError('no witness')
    print('ALL SELECTED SHARED ACTUAL CHECKS PASS')
