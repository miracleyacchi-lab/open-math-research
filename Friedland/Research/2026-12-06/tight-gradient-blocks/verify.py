"""Finite-field audits for tight-block pencils and paired-permutation gradients.
All linear algebra exact modulo an odd prime. No extrapolation from samples.
"""
from collections import Counter
from itertools import combinations
import numpy as np
from numba import njit

@njit(cache=True)
def inv(a,p):
    b=1;e=p-2
    while e:
        if e%2:b=b*a%p
        a=a*a%p;e//=2
    return b

@njit(cache=True)
def eliminate(A,p,full=True):
    A=A.copy()%p
    m,n=A.shape; k=0; piv=np.empty(min(m,n),np.int64)
    for j in range(n):
        i=k
        while i<m and A[i,j]==0:i+=1
        if i==m:continue
        if i!=k:
            tmp=A[k].copy();A[k]=A[i];A[i]=tmp
        a=inv(A[k,j],p)
        for c in range(j,n):A[k,c]=A[k,c]*a%p
        for i in range(0 if full else k+1,m):
            if i==k:continue
            a=A[i,j]
            if a:
                for c in range(j,n):A[i,c]=(A[i,c]-a*A[k,c])%p
        piv[k]=j;k+=1
        if k==m:break
    return A,piv[:k]

def rank(A,p):
    A=np.ascontiguousarray(A,dtype=np.int64)
    if min(A.shape)==0:return 0
    return len(eliminate(A,p,False)[1])

def null(A,p):
    A=np.ascontiguousarray(A,dtype=np.int64)
    R,I=eliminate(A,p,True);n=A.shape[1];J=np.setdiff1d(np.arange(n),I)
    K=np.zeros((len(J),n),np.int64);K[np.arange(len(J)),J]=1
    if len(I):K[:,I]=-R[:len(I),J].T%p
    return K

def rcut(L,I,p):
    return rank(L[list(I)].reshape(-1,L.shape[-1]),p)

def all_cuts(L,p):
    m=len(L);tight=[];weak=True
    for k in range(1,m+1):
        for I in combinations(range(m),k):
            r=rcut(L,I,p)
            weak &= r>=k+1
            if r==k+1:tight.append(frozenset(I))
    blocks=sorted([I for I in tight if not any(I<J for J in tight)],key=lambda x:min(x)) if weak else []
    return weak,blocks

def mates(L,p,rng):
    m,_,S=L.shape;c=rng.integers(0,p,m)
    reps=(L[:,0]+c[:,None]*L[:,1])%p
    K=null(reps,p)
    if len(K)!=S-m:return False,[]
    Z=L[:,1]@K.T%p
    if np.any(np.all(Z==0,axis=1)):return False,[]
    groups={}
    for h,z in enumerate(Z):
        a=int(z[np.flatnonzero(z)[0]])
        key=tuple((z*pow(a,-1,p)%p).tolist());groups.setdefault(key,[]).append(h)
    return True,sorted([frozenset(v) for v in groups.values()],key=lambda x:min(x))

def differential(L,Q,x,p):
    s=L@x%p
    if np.any(np.all(s==0,axis=1)):return None
    rows=(s[:,1,None]*L[:,0]-s[:,0,None]*L[:,1])%p
    a,b=x@Q[0]@x%p,x@Q[1]@x%p
    if a==0 and b==0:return None
    g=(b*(Q[0]@x%p)-a*(Q[1]@x%p))%p
    return rank(rows,p),rank(np.vstack([rows,g]),p)

def symprod(a,b,p):return (np.outer(a,b)+np.outer(b,a))%p

def degree_two_components(L,blocks,p):
    spaces=[];S=L.shape[-1]
    for I in blocks:
        X=L[sorted(I)].reshape(-1,S);R,P=eliminate(X,p,True);spaces.append(R[:len(P)])
    comps=[]
    for i,A in enumerate(spaces):
        comps.append(np.array([symprod(A[j],A[k],p).ravel() for j in range(len(A)) for k in range(j,len(A))]))
        for B in spaces[i+1:]:comps.append(np.array([symprod(a,b,p).ravel() for a in A for b in B]))
    return comps

def in_component(Q,comps,p):
    D=Q.reshape(2,-1)
    return any(rank(np.vstack([C,D]),p)==rank(C,p) for C in comps)

def abstract(p,rng):
    count=Counter()
    for trial in range(100):
        m=int(rng.integers(2,8));S=m+int(rng.integers(2,5))
        # Different block sizes; each block is a pencil star, blocks generic relative to one another.
        sizes=[];left=m
        while left:
            s=int(rng.integers(1,left+1));sizes.append(s);left-=s
        L=[];bases=[];off=0
        for s in sizes:
            A=rng.integers(0,p,(s+1,S));assert rank(A,p)==s+1
            bases.append(A)
            L.extend([np.array([A[0],A[j+1]]) for j in range(s)])
        L=np.array(L);ok,blocks=all_cuts(L,p);assert ok
        expected=[]
        for s in sizes:expected.append(frozenset(range(off,off+s)));off+=s
        assert blocks==expected,(sizes,blocks)
        ok,parts=mates(L,p,rng)
        if not ok or parts!=blocks:
            count['representative_specialization_failures']+=1
        else:count['decomposition_certificates']+=1
        comps=degree_two_components(L,blocks,p)
        # Same-block squares and cross-block products are coprime by independence.
        A=bases[0];Q=np.array([np.outer(A[0],A[0]),np.outer(A[1],A[1])])%p
        assert in_component(Q,comps,p)
        test=[('dependent',Q)]
        if len(bases)>=2:
            B=bases[1];Q=np.array([symprod(A[0],B[0],p),symprod(A[1],B[1],p)])
            assert in_component(Q,comps,p)
            test.append(('dependent',Q))
        # Generic quadratics: rank>=3 implies irreducible, and nonproportional implies coprime.
        raw=rng.integers(0,p,(2,S,S));Q=(raw+raw.transpose(0,2,1))%p
        assert rank(Q[0],p)>=3 and rank(Q.reshape(2,-1),p)==2
        test.append(('dependent' if in_component(Q,comps,p) else 'independent',Q))
        for kind,Q in test:
            x=rng.integers(0,p,S);r=differential(L,Q,x,p)
            if r is None or r[0]!=m:
                count['direction_specialization_failures']+=1;continue
            assert r[1]==m+(kind=='independent'),(p,kind,r,m)
            count[kind+'_quadratic_checks']+=1
        count['arrangements']+=1
        count['nonsingleton_blocks']+=sum(s>1 for s in sizes)
    print('abstract',p,dict(count),flush=True)

# Actual group-only row pencils (noncyclic derangement allowed).
def pencils(B,C,p,pred):
    q,n,U=B.shape;V=C.shape[-1];out=[]
    for h in range(n):
        i=pred[h]
        cols=[np.outer(B[j,k]-B[j,h],C[j,k]-C[j,h]).ravel() for j in range(q) for k in range(n) if k!=h]
        cols += [np.outer(B[k,i]-B[k,h],C[j,i]-C[j,h]).ravel() for j in range(q) for k in range(q) if j!=k]
        L=null(np.array(cols),p).reshape(-1,U,V)
        if len(L)!=2:return None
        PB=np.hstack((-B[:,h].T,np.eye(U,dtype=np.int64)))
        PC=np.hstack((-C[:,h].T,np.eye(V,dtype=np.int64)))
        out.append(PB.T@L@PC%p)
    return np.array(out)

def paired_pred(n):
    # special cycle contains base i=0; remaining rows transpositions.
    ell=2 if n%2==0 else 3
    pred=np.arange(n);pred[:ell]=np.roll(np.arange(ell),1)
    for i in range(ell,n,2):pred[i]=i+1;pred[i+1]=i
    return pred,ell

def actual_gradients(B,C,L,j,p):
    q,n,U=B.shape;V=C.shape[-1];u=q+U;v=q+V
    x=np.r_[np.eye(q,dtype=np.int64)[j],B[j,0]];y=np.r_[np.eye(q,dtype=np.int64)[j],C[j,0]]
    assert not np.any(np.einsum('i,hkij,j->hk',x,L,y)%p)
    fx=np.arange(u)!=j;fy=np.arange(v)!=j
    g=np.concatenate(((L@y)[:,:,fx],(x@L)[:,:,fy]),axis=2)%p
    assert not np.any(g[0])
    return g[1:],L[0][:,fx,:][:,:,fy]

def actual(p,rng,cases):
    cnt=Counter()
    for q,u,v,n in cases:
        A=u-2*q;B0=v-2*q;U=u-q;V=v-q;S=u+v-2
        joint=min(U,2*V,A+2*B0)+min(V,2*U,B0+2*A)
        pred,ell=paired_pred(n)
        B=rng.integers(0,p,(q,n,U));C=rng.integers(0,p,(q,n,V));L=pencils(B,C,p,pred)
        cnt['formats']+=1
        if L is None:
            cnt['pencil_specialization_failures']+=1;continue
        for j in (0,q-1):
            g,Q=actual_gradients(B,C,L,j,p);cnt['base_points']+=1
            er=rank(np.hstack([Q[0],Q[1]]),p)+rank(np.vstack([Q[0],Q[1]]),p)
            assert er<=joint
            cnt['joint_dimension_formula_attained']+=er==joint
            cnt['own_bilinear_rank_ge3']+=max(rank(Q[0],p),rank(Q[1],p))>=3
            # Individual gradients and special subset. Full-rank cuts over entire outside orbit.
            ind=all(rank(g[h],p)==2 for h in range(len(g)));cnt['individual_planes_full']+=ind
            spec=list(range(ell-1));outside=list(range(ell-1,n-1));sok=rcut(g,spec,p)>=len(spec)+1
            cnt['special_subset_rank']+=sok
            cuts=[]
            for k in range(len(spec)+1):
                for J in combinations(spec,k):
                    r=rcut(g,outside+list(J),p);cuts.append(r>=len(outside)+k+2)
                    cnt['large_cut_tests']+=1;cnt['large_cut_pass']+=cuts[-1]
            ok,blocks=mates(g,p,rng)
            cnt['weak_cut_certificates']+=ok
            if ok:
                cnt['strict_cut_certificates']+=all(len(I)==1 for I in blocks)
                cnt['max_block_at_most_2']+=max(map(len,blocks))<=2
                if len(g)<=10:
                    ok1,blocks1=all_cuts(g,p);assert ok1 and blocks==blocks1
                    cnt['exhaustive_cross_checks']+=1
            # Symmetry theorem concerns generic factors, not each specialization's all cuts.
            if ind and sok and all(cuts) and er>=7:
                cnt['generic_symmetry_certificates']+=1
            # independent direct differential check using actual quadratic forms
            D=np.zeros((2,S,S),np.int64);D[:,:u-1,u-1:]=Q;D[:,u-1:,:u-1]=Q.transpose(0,2,1)
            rr=differential(g,D,rng.integers(0,p,S),p)
            cnt['direct_augmented_full']+=rr is not None and rr==(n-1,n)
            if not(ind and sok and all(cuts) and er>=7):print('uncertified sample',p,(q,u,v,n),j,ind,sok,cuts,er,joint,flush=True)
    print('actual',p,dict(cnt),flush=True)

def choose_cases():
    cases=[]
    for q in range(2,9):
        pool=[]
        for u in range(2*q+1,4*q):
            for v in range(u,51):
                if (u*v-2)%q:continue
                n=(u*v-2)//q-u-v+2;S=u+v-2
                if not v<=n<=min(44,(u-1)*(v-1),S-1):continue
                if (n*u*v+n+S-1)//(n+S)!=n*q+1:continue
                pool.append((q,u,v,n))
        for parity in (0,1):
            P=[x for x in pool if x[-1]%2==parity]
            if P:cases.append(min(P,key=lambda x:(x[-1]*(x[1]-q)*(x[2]-q),x)))
    return cases

if __name__=='__main__':
    cases=choose_cases();print('cases',cases,flush=True)
    for p in (1009,1013):
        rng=np.random.default_rng(2026120618+p)
        abstract(p,rng);actual(p,rng,cases)
