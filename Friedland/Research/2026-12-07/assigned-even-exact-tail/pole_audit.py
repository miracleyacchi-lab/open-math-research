"""Audit the leading-pole matrix of the proof, including actual coefficients.
For an ordinary block only the selected pair contributes at pole order one.
The exceptional block has a primary order-two cluster and three order-one
secondary collisions on genuine common tail arrays.
"""
import numpy as np
from verify import (rank_mod, invmod, flatten, core_rows, plan, lines,
                    constrained_pair, matchings)


def maps(U,V,i,p):
    # Actual row and column quotient coordinates of e0; dictionary of edges.
    s,k,d=U.shape;du={};dv={};c={};b={};e0=np.eye(d,dtype=np.int64)[0]
    js=[j for j in range(s) if j!=i]
    for t in range(k):
        for j in js:
            h=(t+j-i)%k
            du[t,h]=(U[j,t]-U[i,t])%p
            dv[t,h]=(V[j,t]-V[i,h])%p
    for t in range(k):
        es=[(t,(t+j-i)%k) for j in js]
        B=invmod(np.stack([dv[e] for e in es],axis=1),p)
        if B is None:return None
        for e,v in zip(es,B@e0%p):c[e]=int(v)
    for h in range(k):
        es=[((h+i-j)%k,h) for j in js]
        B=invmod(np.stack([du[e] for e in es],axis=1),p)
        if B is None:return None
        for e,v in zip(es,B@e0%p):b[e]=int(v)
    return du,dv,c,b


def scalar_pole(U,V,i,cluster,p):
    s,k,d=U.shape;N=d*d-1
    Q=maps(U,V,i,p)
    if Q is None:return None
    du,dv,c,b=Q;J=np.zeros((2*k,N),np.int64)
    for (t,h),u in du.items():
        if t not in cluster or h not in cluster:continue
        w=pow((h-t)%p,-1,p);v=flatten(u,dv[t,h])%p
        J[t]-=(c[t,h]*w%p)*v
        J[k+(h+i)%k]+=(b[t,h]*w%p)*v
    return J%p


def block_witness(d,k,i,c,tag,L,p,rng):
    s=d+1;N=d*d-1;A,B,R=matchings(d,k,tag,i);Sa=set(A);Sb=set(B)
    cluster=set(range(k))-set(R)
    e0=np.eye(d,dtype=np.int64)[0]
    selected=[t for t in sorted(cluster)]+[k+(t+i)%k for t in sorted(cluster)]
    cols=np.array([j*d+l-1 for j in range(1,d) for l in range(1,d)]) if tag=='small' else np.arange(N)
    target=(d-1)**2 if tag=='small' else N-int(L is not None)
    for trial in range(100):
        # Independent difference vectors for the distinguished pair.
        U=rng.integers(p,size=(s,k,d),dtype=np.int64);V=rng.integers(p,size=(s,k,d),dtype=np.int64)
        for t in range(k):
            for j in range(s):
                if i==j:continue
                h=(t+j-i)%k;u,v=constrained_pair(rng,d,p,L)
                U[j,t]=(U[i,t]+u)%p;V[j,t]=(V[i,h]+v)%p
        Q=maps(U,V,i,p)
        if Q is None:continue
        du,dv,cc,bb=Q
        if any(cc[e]==0 for e in Sa) or any(bb[e]==0 for e in Sb):continue
        # A symbolic scaling parameter has row weights alpha and column
        # weights beta. Verify at nonzero values and compare the actual map.
        for delta in (1,2,3,5,7,11,13):
            UU=U.copy();VV=V.copy();J=np.zeros((2*k,N),np.int64)
            for (t,h),u in du.items():
                j=next(j for j in range(s) if j!=i and (t+j-i)%k==h)
                alpha=1 if (t,h) in Sa else delta;beta=1 if (t,h) in Sb else delta
                UU[j,t]=(U[i,t]+alpha*u)%p;VV[j,t]=(V[i,h]+beta*dv[t,h])%p
                if t in cluster and h in cluster:
                    w=pow((h-t)%p,-1,p);z=flatten(u,dv[t,h])%p
                    J[t]-=(cc[t,h]*w*alpha%p)*z
                    J[k+(h+i)%k]+=(bb[t,h]*w*beta%p)*z
            JJ=scalar_pole(UU,VV,i,cluster,p)
            assert JJ is not None and np.array_equal(J%p,JJ)
            if rank_mod(JJ[selected][:,cols],p)!=target:continue
            if L is not None:assert not np.any(JJ@L.reshape(-1)[1:]%p)
            H=np.zeros((len(selected),2*s*N),np.int64);H[:,(2*i+c)*N:(2*i+c+1)*N]=JJ[selected]
            if tag!='primary':return [H],trial,delta
            # The other pairs' quotient bases must be genuine at this same
            # tail point. In the primary block no kernel hyperplane is imposed.
            qs=[maps(UU,VV,j,p) for j in range(s)]
            if any(x is None for x in qs):continue
            C=[(t+i)%k for t in R];reserved={('y',t) for t in R}|{('z',t) for t in C}
            want=[('y',R[0],0),('y',R[1],1),('z',C[0],3)]
            out={slot:np.zeros(2*s*N,np.int64) for slot in reserved}
            good=True
            for axis,idx,j in want:
                j2=next(x for x in range(s) if x not in (i,j))
                if axis=='y':t=idx;h=(t+j2-j)%k
                else:t=(idx-j2)%k;h=(idx-j)%k
                a0,b0,cc0,bb0=qs[j]
                # Only the two indices t,h collide at this secondary pole.
                for edge in [(t,h),(h,t)]:
                    if edge not in a0:continue
                    t1,h1=edge;w=pow((h1-t1)%p,-1,p);z=flatten(a0[edge],b0[edge])%p
                    for slot,fac in [(('y',t1),-cc0[edge]*w),(('z',(h1+j)%k),bb0[edge]*w)]:
                        if slot not in reserved:continue
                        assert slot==(axis,idx)
                        # At slope 3: F(1,3)=-f_1+2f_2.
                        out[slot][2*j*N:(2*j+1)*N]+=(-fac%p)*z
                        out[slot][(2*j+1)*N:(2*j+2)*N]+=(2*fac%p)*z
                LL=lines(d)[0][j,0].reshape(-1)[1:]
                if int(out[axis,idx][2*j*N:(2*j+1)*N]@LL)%p==0:good=False
            if good:return [H,np.stack([out[axis,idx]%p for axis,idx,_ in want])],trial,delta
    raise AssertionError(('block retry limit',d,k,i,c,tag,p))


def check(d,p):
    rng=np.random.default_rng(27381+d);s=d+1;N=d*d-1;L=lines(d)[0] if d%2==0 else {}
    rows=[core_rows(d,p)];tries=0
    for i,c,k,tag in plan(d):
        H,t,delta=block_witness(d,k,i,c,tag,L.get((i,c)),p,rng);rows.extend(H);tries+=t
    J=np.concatenate(rows);r=rank_mod(J,p);assert r==2*s*N
    print('POLE_COEFFICIENTS',p,'d',d,'shape',J.shape,'rank',r,'block_retries',tries,flush=True)

if __name__=='__main__':
    for p in (1009,1013):
        for d in (4,5,6,7):check(d,p)
    print('ALL_ACTUAL_POLE_COEFFICIENT_AUDITS',8,flush=True)
