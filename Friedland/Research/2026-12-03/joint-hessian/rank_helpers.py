"""Exact modular checks for the projection/increment research. Offline.
The characteristic-zero theorems are proved separately in THEOREM.md.
Finite-field rank witnesses only certify lower bounds over C.
"""
from pathlib import Path
from math import isqrt
import sys, numpy as np
from numba import njit
ROOT=Path(__file__).parent
@njit(cache=True)
def elim(A,p,inv,full=False):
    A=A.copy()%p; h=0; P=np.empty(min(A.shape),np.int64)
    for j in range(A.shape[1]):
        if h==A.shape[0]:break
        z=h
        while z<A.shape[0] and A[z,j]==0:z+=1
        if z==A.shape[0]:continue
        for k in range(A.shape[1]): A[h,k],A[z,k]=A[z,k],A[h,k]
        v=inv[A[h,j]]
        for k in range(j,A.shape[1]):A[h,k]=A[h,k]*v%p
        for i in range(0 if full else h+1,A.shape[0]):
            if i==h:continue
            v=A[i,j]
            if v:
                for k in range(j,A.shape[1]): A[i,k]=(A[i,k]-v*A[h,k])%p
        P[h]=j;h+=1
    return A,P[:h]
INV={}
def rr(A,p,full=False):
    if p not in INV:INV[p]=np.array([0]+[pow(i,-1,p) for i in range(1,p)],np.int64)
    return elim(np.asarray(A,dtype=np.int64),p,INV[p],full)
def rank(A,p):return len(rr(A,p)[1])
def null(A,p):
    R,I=rr(A,p,True);J=np.setdiff1d(np.arange(A.shape[1]),I)
    N=np.zeros((A.shape[1],len(J)),np.int64);N[J,np.arange(len(J))]=1;N[I,:]=-R[:len(I),J]%p
    assert not np.any(A@N%p);return N

def expected(a,b,c):return (a*b*c+a+b+c-3)//(a+b+c-2)
def criterion(u,v,w,r):
    assert r>=u-1
    t=r-u+1
    return max(0,v-t)*max(0,w-t)>r-t

def product_budget(a,b,c,p):
    return max(u*v*min(c,p+2-u-v) for u in range(1,min(a,p)+1) for v in range(1,min(b,p+1-u)+1))

def tail(h,free=True):
    return h*(h+1)//2+(2*(h-1) if free and h>=2 else 0)

def arithmetic():
    count=checks=0;bad=0;bridge_candidates=0;boundary=0
    for a in range(4,31):
        for b in range(a,61):
            s=a+b-2;B=(a-1)*(b-1)
            for c in range(b,B+1):
                r=expected(a,b,c)-1
                if c==B:
                    assert criterion(c,a,b,r)
                    boundary+=1;continue
                count+=1
                t=r-c+1;delta=B+1-c
                assert t>=2 and c*delta<=t*(s+c)
                if t<a:
                    assert delta<=3*t-1<=(t-1)*(s-t+1)
                for u,v,w in ((a,b,c),(b,a,c),(c,a,b)):
                    assert not criterion(u,v,w,r),(a,b,c,r,u)
                    checks+=1
                if a*b*c-r*(s+c)<=4:bridge_candidates+=1
    for a in range(3,11):
        for b in range(a,14):
            for c in range(b,18):
                d=a+b+c-2
                for p in range(1,d+1):
                    F=product_budget(a,b,c,p)
                    literal=max(u*v*w for u in range(1,a+1) for v in range(1,b+1) for w in range(1,c+1) if u+v+w<=p+2)
                    assert F==literal
                    if p>=4:
                        for u in range(1,a+1):
                            for v in range(1,b+1):
                                w=min(c,p+2-u-v)
                                if w>=1 and u*v*w==F:assert min(u,v,w)>=2
    print('ARITHMETIC',dict(nonboundary_formats=count,axis_rank1_exclusions=checks,boundary_exceptions=boundary,conditional_bridge_candidates=bridge_candidates),flush=True)

def literal(X,Y,Z):
    a,b,c=X.shape[1],Y.shape[1],Z.shape[1]; rows=[]
    E=[np.eye(d,dtype=np.int64) for d in (a,b,c)]
    for x,y,z in zip(X,Y,Z):
        for u in E[0]:rows.append(np.einsum('i,j,k->ijk',u,y,z).ravel())
        for v in E[1]:rows.append(np.einsum('i,j,k->ijk',x,v,z).ravel())
        for w in E[2]:rows.append(np.einsum('i,j,k->ijk',x,y,w).ravel())
    return np.asarray(rows,dtype=np.int64).reshape(-1,a*b*c)

def reduced(X,Y,Z,p):
    r,a=X.shape;b=Y.shape[1];c=Z.shape[1]
    V=null(np.einsum('ri,rj->rij',X,Y).reshape(r,-1),p)
    assert V.shape[1]==a*b-r
    U=[]
    for x,y in zip(X,Y):
        M=np.vstack([np.kron(np.eye(a,dtype=np.int64),y[None,:]),np.kron(x[None,:],np.eye(b,dtype=np.int64))])@V%p
        R,P=rr(M,p,True);U.append(R[:len(P)])
    Q=np.vstack([np.hstack([int(t)*M%p for t in z]) for M,z in zip(U,Z)])
    return r*c+rank(Q,p),Q.shape

# Test bridge at r0-1, not full rank at r0. None of these format proofs relies on
# interpreting a finite-field rank defect as an upper bound in characteristic zero.
BRIDGE=[(5,5,9),(6,8,8),(5,7,22),(6,6,23),(5,9,22),(5,8,26),(7,7,25),(8,8,22),(5,11,29),(6,13,21),(8,8,31),(10,10,23),(7,13,23),(5,20,25)]
def bridge():
    saved={};total=0
    for p in (1009,1013):
        for a,b,c in BRIDGE:
            r=expected(a,b,c)-1;N=a*b*c;d=a+b+c-2;k=N-r*d
            assert 1<=k<=4 and 4<=a<=b<=c<(a-1)*(b-1)
            rng=np.random.default_rng(90907+10000*a+100*b+c+p)
            for attempt in range(1,5):
                X,Y,Z=[rng.integers(0,p,(r,z),dtype=np.int64) for z in (a,b,c)]
                f,sh=reduced(X,Y,Z,p)
                if f==r*d:break
            assert f==r*d,(a,b,c,p,f,r*d)
            tag=f'{a}_{b}_{c}_{p}';saved[tag+'_X']=X;saved[tag+'_Y']=Y;saved[tag+'_Z']=Z
            print('BRIDGE',dict(shape=(a,b,c),p=p,points=r,expected_rank=r+1,rank_lower=f,remaining=k,reduced_shape=sh,attempt=attempt),flush=True);total+=1
    np.savez_compressed(ROOT/'bridge_witnesses.npz',**saved)
    print('BRIDGE_SUMMARY',total,flush=True)

def replay():
    C=np.load(ROOT/'bridge_witnesses.npz');count=literal_count=0
    for a,b,c in BRIDGE:
        for p in (1009,1013):
            tag=f'{a}_{b}_{c}_{p}';X,Y,Z=[C[tag+'_'+v] for v in 'XYZ'];r=X.shape[0]
            f,_=reduced(X,Y,Z,p);assert f==r*(a+b+c-2);count+=1
            if a*b*c<=420:
                # Independent unreduced matrix and reversed row and column ordering.
                l=rank(literal(X,Y,Z)[::-1,::-1],p);assert l==f;literal_count+=1
                rng=np.random.default_rng(p+1);new=[np.vstack([M,rng.integers(0,p,(1,M.shape[1]))]) for M in (X,Y,Z)]
                assert rank(literal(*new),p)==a*b*c
            print('REPLAY',dict(shape=(a,b,c),p=p,rank=f),flush=True)
    print('REPLAY_SUMMARY',dict(reduced=count,literal=literal_count),flush=True)

def curves():
    count=steps=free_checks=0
    for p in (1009,1013):
        for a,b,c in [(3,3,3),(3,5,5),(3,4,4),(4,4,4),(4,4,5),(4,4,8),(4,4,9),(5,5,5),(5,5,9),(5,6,7),(5,8,9),(6,7,10)]:
            N=a*b*c;d=a+b+c-2;r0=expected(a,b,c);rng=np.random.default_rng(p+1000*a+100*b+c)
            # independent random tuples, nested; genericity is not claimed from a sample.
            X,Y,Z=[rng.integers(0,p,(r0+2,z),dtype=np.int64) for z in (a,b,c)]
            f=[0]
            for i in range(1,r0+3):
                f.append(rank(literal(X[:i],Y[:i],Z[:i]),p))
                if f[-1]==N:break
            increments=np.diff(f).tolist();assert f[-1]==N
            assert all(x>=y for x,y in zip(increments,increments[1:]))
            assert all(x==d or x>y for x,y in zip(increments,increments[1:]))
            for i,q in enumerate(increments):
                k=N-f[i];assert k<=product_budget(a,b,c,q);steps+=1
                if a>=4 and c<(a-1)*(b-1) and i>=r0-1:
                    assert k<=product_budget(a,b,c,q)-(1 if q>=3 else 0);free_checks+=1
            print('CURVE',dict(shape=(a,b,c),p=p,r0=r0,observed_R=len(increments),increments=increments),flush=True);count+=1
    print('CURVE_SUMMARY',dict(curves=count,increment_checks=steps,rank1_free_checks=free_checks),flush=True)

def extremal():
    # Restriction isomorphism equality, both all-three-factor and two-factor cases.
    for p in (1009,1013):
        for u,v,w in [(2,2,1),(2,2,2),(2,3,2),(3,3,2),(3,3,3)]:
            a=b=c=4; k=u*v*w;d0=u+v+w-2
            L=np.zeros((a*b*c,k),np.int64);j=0
            for i in range(u):
                for h in range(v):
                    for l in range(w):L[(i*b+h)*c+l,j]=1;j+=1
            rng=np.random.default_rng(p+k);X,Y,Z=[rng.integers(1,p,(1,4)) for _ in range(3)]
            inc=rank(literal(X,Y,Z)@L%p,p)
            assert inc==d0 and k==product_budget(a,b,c,d0)
            print('SATURATED',dict(p=p,product=(u,v,w),k=k,increment=inc),flush=True)
    print('EXTREMAL_SUMMARY',10,flush=True)

if __name__=='__main__':
    for mode in sys.argv[1:] or ['bridge','replay','curves','extremal','arithmetic']:globals()[mode]()
