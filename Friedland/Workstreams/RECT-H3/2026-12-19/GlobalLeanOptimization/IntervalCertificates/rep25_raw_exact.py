#!/usr/bin/env python3
"""Exact F_1009 nonzero minors of actual FRAID/BRAID receiver rows.
No row-rank tolerance: BLAS products on bounded integral doubles, then mod p.
One fixed integer Y/Z for every receiver; h_{epsilon,rho} ranges are the
literal rows of the Laurent proof. Run with OPENBLAS_NUM_THREADS=2.
"""
import hashlib, json, sys, time
import numpy as np

prime=1009
a,b,c=25,100,185
L=a+b-2; R=(a*b*c+L+c-1)//(L+c); sigma=R*(L+c)-a*b*c
M=[(i+1)*R//a-i*R//a for i in range(a)]
K=[b-x for x in M]
d=[M[i]-K[(i+1)%a] for i in range(a)]
ell=[c-M[g]-M[(g-1)%a] for g in range(a)]
N=[R-M[g]-M[(g-1)%a] for g in range(a)]
sg=[(i+1)*sigma//a-i*sigma//a for i in range(a)]
target=[K[g]*ell[g]-N[g]+sg[g] for g in range(a)]
dx=[M[i]*d[i]-target[(i+2)%a] for i in range(a)]
C=[0]; assert sum(dx)==0
for i in range(1,a): C.append(C[-1]+dx[i])
supply=[v-min(C)+6*max(d) for v in C]
q,rem=map(list,zip(*(divmod(supply[i],d[i]) for i in range(a))))
u=[(d[i]-rem[i])%2 for i in range(a)]
p=[M[i]-q[i]-1-u[i] for i in range(a)]
demand=[d[i]-rem[i]+u[i] for i in range(a)]
def color(m,v,w): return int(v!=w and (m>>min(v,w))&1)
def total(m): return sum(color(m,v,w) for v in range(6) for w in range(6))
mask=[next(m for m in range(32) if total(m)==demand[i]) for i in range(a)]
assert min(q)>=6
starts=np.cumsum([0]+M)
donor=[np.arange(starts[i],starts[i+1]) for i in range(a)]

def fixed(name, n):
    data=hashlib.shake_256(('rect-H3-BRAID-25-100-185-1502-fixed-seed-20261219-v1-'+name).encode()).digest(2*R*n)
    return (np.frombuffer(data,dtype='<u2').astype(np.int64).reshape((R,n))%prime).astype(np.float64)
Y=fixed('Y', b)
T=fixed('Z', c)
def digest(A): return hashlib.sha256(A.astype('<u2').tobytes()).hexdigest()
def mod(A): return np.remainder(A, prime)
def inv(x): return pow(int(x),-1,prime)

def rref(A):
    B=A.copy(); r=0; piv=[]
    for j in range(B.shape[1]):
        nz=np.flatnonzero(B[r:,j])
        if nz.size==0: continue
        k=r+int(nz[0]); B[[r,k]]=B[[k,r]]
        B[r]=mod(B[r]*inv(B[r,j]))
        z=B[:,j:j+1].copy(); z[r]=0
        B=mod(B-z*B[r])
        piv.append(j); r+=1
        if r==B.shape[0]: break
    return B, np.array(piv,dtype=np.int64)

def inverse(A):
    B,piv=rref(np.concatenate((A,np.eye(len(A))),axis=1))
    assert np.array_equal(piv,np.arange(len(A)))
    Ai=B[:,len(A):]
    assert np.array_equal(mod(A@Ai),np.eye(len(A)))
    return Ai

def quotient(X, raw):
    A,piv=rref(X)
    assert len(piv)==len(X)
    rest=np.setdiff1d(np.arange(X.shape[1]),piv)
    Q=mod(raw[:,rest]-raw[:,piv]@A[:,rest])
    assert not np.any(mod(X[:,rest]-X[:,piv]@A[:,rest]))
    return Q,piv

def kernel(A):
    B,piv=rref(A.T)
    assert len(piv)==A.shape[1]
    free=np.setdiff1d(np.arange(A.shape[0]),piv)
    W=np.zeros((len(free),A.shape[0]))
    W[:,free]=np.eye(len(free))
    W[:,piv]=mod(-B[:,free].T)
    assert not np.any(mod(W@A))
    return W

def free_at(W, idx, YA):
    """Basis of Wi whose listed coordinates all vanish; pivots certify rank."""
    if len(idx)==0: return W
    B,piv=rref(W[:,idx].T)
    assert len(piv)==len(idx)
    free=np.setdiff1d(np.arange(len(W)),piv)
    Ws=mod(W[free]-B[:,free].T@W[piv])
    assert not np.any(Ws[:,idx])
    assert not np.any(mod(Ws@YA))
    return Ws

def block_order(B):
    B=B.copy(); perm=np.arange(len(B))
    for j in range(B.shape[1]):
        r=np.flatnonzero(B[j:,j])
        if not len(r): return None
        k=j+int(r[0]); B[[j,k]]=B[[k,j]]
        perm[[j,k]]=perm[[k,j]]
        B[j]=mod(B[j]*inv(B[j,j]))
        B[j+1:]=mod(B[j+1:]-B[j+1:,j:j+1]*B[j])
    return perm

def full_minor(X,BS=48):
    assert np.all(np.isfinite(X)) and X.shape[1]>=X.shape[0]
    # Choosing n columns is safe for this fixed witness only if every pivot
    # succeeds. This is not a probabilistic rank result or a numerical norm.
    X=X[:,:X.shape[0]].copy(); tr=[]
    while len(X):
        w=min(BS,len(X)); perm=block_order(X[:,:w])
        if perm is None: return False,tr
        U=X[perm[:w]]; D=X[perm[w:]]
        Ui=inverse(U[:,:w])
        tr.append(digest(U[:,:w]))
        X=mod(D[:,w:]-mod(D[:,:w]@Ui)@U[:,w:])
    return True,tr

PY=[]; Ypivot=[]
for g in range(a):
    B,pv=quotient(Y[donor[g]],Y)
    assert B.shape==(R,K[g])
    PY.append(B);Ypivot.append(pv)
W=[kernel(PY[(i+1)%a][donor[i]]) for i in range(a)]
assert all(W[i].shape==(d[i],M[i]) for i in range(a))

def derivatives(i,g,mode,V):
    w=W[i]; Ai=PY[(i+1)%a][donor[i]]
    head=p[i]+u[i]; n=head; h0=n+1
    yc=V[:p[i]]; ys=V[:head]
    for v in range(M[i]):
        if v<p[i]:
            if mode=='A':
                rows=mod(w[:,:p[i]]@yc-w[:,v:v+1]*V[v])
            else: continue
        elif v<head: # parity
            if mode=='A': rows=mod(free_at(w,[n],Ai)[:,:p[i]]@yc)
            else:
                j=np.flatnonzero(w[:,n]); assert j.size
                t=mod(w[j[0]]*inv(w[j[0],n]))
                assert t[n]==1 and not np.any(mod(t@Ai))
                rows=V[[n]]  # the literal epsilon-scaled parity row
        elif v==n:
            if mode=='A': continue
            rows=mod(w[:,:head]@ys)
        elif h0<=v<h0+6:
            group=[j for j in range(h0,h0+6) if j!=v]
            # Complement-minor membership witnesses for each internal delta.
            B,piv=rref(w[:,group].T); assert len(piv)==5
            H=inverse(w[piv][:,group])
            Wunits=mod(H@w[piv])
            assert np.array_equal(Wunits[:,group],np.eye(5))
            assert not np.any(mod(Wunits@Ai))
            selected=[j for j in group if color(mask[i],v-h0,j-h0)==int(mode=='A')]
            rows=mod(-V[selected])
            if mode=='B':
                resid=mod(free_at(w,group,Ai)[:,:head]@ys) # gamma=1
                rows=np.concatenate((rows,resid),axis=0)
        else:
            if mode=='A': continue
            gamma=v-h0-6+2
            rows=mod(inv(gamma)*(w[:,:head]@ys))
        assert len(rows)<=d[i]
        if len(rows): yield starts[i]+v,rows

def main():
    print('prime',prime,'Y',digest(Y),'Z',digest(T),'R',R,flush=True)
    modes=list(range(a)) if len(sys.argv)<2 else [int(sys.argv[1])]
    evidence=[]
    for g in modes:
        start=time.monotonic()
        i=(g-2)%a;j=(g-3)%a
        heads=np.concatenate((donor[g],donor[(g-1)%a]))
        exterior=np.setdiff1d(np.arange(R),heads)
        P=PY[g]
        Q,zpivot=quotient(T[heads],T)
        assert Q.shape==(R,ell[g])
        rowsets=[(int(t),P[[t]]) for t in np.concatenate((donor[i],donor[j]))]
        for side,don in [('A',i),('B',j)]:
            rowsets+=list(derivatives(don,g,side,P[donor[don]]))
        rowsets.extend((int(k),P[[k]]) for k in exterior if k not in range(starts[i],starts[i+1]) and k not in range(starts[j],starts[j+1]))
        # row vectors outer products, same raw middle/third marks in this
        # receiver AND in all other receivers.
        A=np.concatenate([mod(V[:,:,None]*Q[t][None,None,:]).reshape((len(V),-1))
              for t,V in rowsets],axis=0).T
        assert A.shape==(K[g]*ell[g],K[g]*ell[g]+sg[g]),(g,A.shape)
        ok,tr=full_minor(A)
        print(g,A.shape,digest(A),ok,round(time.monotonic()-start,3),flush=True)
        evidence.append(dict(g=g,shape=A.shape,sha256=digest(A),verified=ok,pivY=Ypivot[g].tolist(),
          pivZ=zpivot.tolist(),schurPivotBlocks=tr))
        if not ok: raise RuntimeError(f'minor failed at g={g}')
    fn='/tmp/h3-braid-laurent-audit/REP25-finite-prime'+('' if len(sys.argv)<2 else '-g'+sys.argv[1])+'.json'
    with open(fn,'w') as fp:
        json.dump(dict(prime=prime,dimensions=[a,b,c],R=R,Y=digest(Y),Z=digest(T),receivers=evidence),fp,indent=2)
if __name__=='__main__': main()
