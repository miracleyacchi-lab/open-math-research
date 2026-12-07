"""Exact local pair-only mixed-arm ranks, allowing reused edges."""
import numpy as np
from verify import inv,rank


def check(d,K,B,p,rng):
    keep=[i*d+j for i in range(d) for j in range(d) if not(i==j and i<K)]
    Q=len(keep);E=np.eye(d,dtype=np.int64)[:,:K]
    # Own heads standard, own tails zero; every external head has y=e_t,
    # z=e_{t+1}. The external differences (label,t) are independent.
    for trial in range(30):
        tau=rng.choice(np.arange(1,p),B,replace=False);lam=rng.choice(np.array([x for x in range(1,p) if x not in set(tau)]),K,replace=False)
        U=rng.integers(p,size=(B,d,d),dtype=np.int64);V=rng.integers(p,size=(B,d,d),dtype=np.int64)
        J=np.zeros((2*K*B,2*Q),np.int64);good=True
        for t in range(B):
            h=(t+1)%B;P=inv(V[t].T,p);R=inv(U[t].T,p)
            if P is None or R is None:good=False;break
            C=P@E%p;D=R@E%p;den=pow(int((tau[h]-tau[t])%p),-1,p)
            for j in range(d):
                ev=np.outer(U[t,j],V[t,j]).reshape(-1)[keep]%p
                row=np.concatenate([ev,tau[h]*ev%p]);col=np.concatenate([ev,tau[t]*ev%p])
                J[t*K:(t+1)*K]-=((C[j]*(lam-tau[t])*den)%p)[:,None]*row
                J[(B+h)*K:(B+h+1)*K]+=((D[j]*(lam-tau[h])*den)%p)[:,None]*col
        if not good:continue
        rk=rank(J,p);need=min(2*Q,2*K*B)
        if rk==need:return trial,rk
    raise AssertionError((d,K,B,p,rk,need))


if __name__=='__main__':
 for p in (1009,1013):
    rng=np.random.default_rng(20261207+p);total=high=retry=0
    for d in range(4,13):
        for K in range(1,d+1):
            for B in sorted(set([2,3,d,max(2,(d*d-K)//K),max(2,(d*d-K+K-1)//K)])):
                t,r=check(d,K,B,p,rng);total+=1;high+=2*K>d;retry+=t
    print('LOCAL_PAIR_PASS',p,'checks',total,'overlap_checks',high,'retries',retry,flush=True)
