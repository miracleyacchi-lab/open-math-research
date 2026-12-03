"""Projection certificates and the missing width-five, a=3 seed."""
from verify import *
import json
from pathlib import Path

def projection(P):
    rng=np.random.default_rng(881);cases=literal=full=retry=0
    for a,t in [(4,5),(5,5),(4,7),(6,7),(4,9)]:
        h=t-2;p=(a-1)*(t-1)+1-h;d=a*t-p;star=np.eye(a,dtype=np.int64)[3]
        for b in sorted({1,2,min(p-1,a),p-1}):
            k=p-b
            cut=max(0,b-(2*p)//t)
            for q in sorted({0,max(0,cut-1),cut,cut+1}):
                for attempt in range(10):
                    X=rng.integers(1,P,(p,a));Z=rng.integers(1,P,(p,t));V,N=normals(X,Z,P);S=evaluated(N,star,t,P)
                    if V.shape!=(a*t,d) or any(H.shape!=(a*t,h) for H in N) or any(rr(H,P)!=h for H in S):continue
                    C=rng.integers(1,P,(k+q,p));G=C[:k];Y=null(G,P);D=C[k:]@Y%P
                    if Y.shape!=(p,b):continue
                    R=reduced_map(S,C,t,P)
                    if rr(R,P)!=min(p*h,t*(k+q)):continue
                    if np.any(np.all(Y==0,axis=1)) or (q and np.any(np.all(D==0,axis=1))):continue
                    Rfull=stack([np.hstack([int(g)*N_i%P for g,N_i in zip(row,N)]) for row in G]+[np.hstack([int(y)*S_i%P for y,S_i in zip(row,S)]) for row in C[k:]],p*h)
                    corank=p*h-rr(Rfull,P)
                    assert max(0,p*h-k*d-t*q)<=corank<=max(0,p*h-t*(k+q))
                    if a*b*t<=400:
                        J=jac(X,Y,Z,[star]*q,D,P);assert rr(J,P)==a*b*t-corank;literal+=1
                    if corank==0:full+=1
                    cases+=1;retry+=attempt;break
                else:raise RuntimeError((a,t,b,q,P))
    print('projection',P,'cases',cases,'literal',literal,'full',full,'retries',retry,flush=True)

def seed5():
    # Store literal integer seeds, independently verified over both primes.
    from collections import Counter
    seeds=[]
    for a,base,bs in [(3,225,[8,10,11,12,14]),(4,502,list(range(7,12)))]:
        t,p=5,7;h=(a-1)*(t-1)+1-p
        for b in bs:
            D=p*h+(a*t-p)*(b-p);qf=D//t;qc=(D+t-1)//t
            rng=np.random.default_rng(base+b*100)
            X=rng.integers(1,100,(p,a));Z=rng.integers(1,100,(p,t));DX=rng.integers(1,100,(qc,a));DY=rng.integers(1,100,(qc,b));Y=np.eye(b,dtype=np.int64)[:p]
            ranks=[]
            for P in [1009,1013]:
                V,N=normals(X,Z,P);assert V.shape==(a*t,a*t-p) and all(N_i.shape==(a*t,h) for N_i in N)
                J=jac(X,Y,Z,DX,DY,P);Jf=jac(X,Y,Z,DX[:qf],DY[:qf],P);rf=rr(Jf,P);rc=rr(J,P)
                assert rf==a*b*t-D+t*qf and rc==a*b*t
                assert rank(Jf.T,P)==rf and rank(J.T,P)==rc
                ranks.append((rf,rc))
            print('width5 seed',a,b,'qfloor/qceil',qf,qc,'rank',ranks,flush=True)
            seeds.append(dict(a=a,b=b,t=t,p=p,X=X.tolist(),Z=Z.tolist(),DX=DX.tolist(),DY=DY.tolist(),floor=qf,ceil=qc))
    Path('WIDTH5_SEEDS.json').write_text(json.dumps(seeds,indent=2)+'\n')
    print('width5 seeds',len(seeds),flush=True)
    # Literal lower-rank and adjacent optimal-rank certificates. A separate
    # characteristic-zero Koszul argument proves the missing upper bounds.
    defect_seeds=[]
    for b,q in [(7,3),(9,6)]:
        a,t,p=3,5,7;D=14+8*(b-p)
        rng=np.random.default_rng(9300+b*100)
        X=rng.integers(1,100,(p,a));Z=rng.integers(1,100,(p,t));DX=rng.integers(1,100,(q+1,a));DY=rng.integers(1,100,(q+1,b));Y=np.eye(b,dtype=np.int64)[:p]
        target=[a*b*t-D+5*(q-1),a*b*t-1,a*b*t]
        for P in [1009,1013]:
            ranks=[]
            for k in [q-1,q,q+1]:
                J=jac(X,Y,Z,DX[:k],DY[:k],P);v=rr(J,P);assert rank(J.T,P)==v;ranks.append(v)
            assert ranks==target
            print('width5 exceptional',P,b,'q',q,'adjacent ranks',ranks,flush=True)
        defect_seeds.append(dict(a=a,b=b,t=t,p=p,X=X.tolist(),Z=Z.tolist(),DX=DX.tolist(),DY=DY.tolist(),q=q))
    Path('WIDTH5_DEFECT_SEEDS.json').write_text(json.dumps(defect_seeds,indent=2)+'\n')
    # This is exploratory evidence only, not a characteristic-zero upper bound.
    for P in [1009,1013]:
        for b in [7,9]:
            a,t,p,h=3,5,7,2;D=p*h+(a*t-p)*(b-p);qf=D//t;qc=(D+t-1)//t;ct=Counter()
            for i in range(20):
                rng=np.random.default_rng(225+i+b*100);X=rng.integers(1,100,(p,a));Z=rng.integers(1,100,(p,t));DX=rng.integers(1,100,(qc,a));DY=rng.integers(1,100,(qc,b));Y=np.eye(b,dtype=np.int64)[:p]
                J=jac(X,Y,Z,DX,DY,P);Jf=jac(X,Y,Z,DX[:qf],DY[:qf],P);ct[(rr(Jf,P),rr(J,P))]+=1
            print('unresolved width5 exploratory',P,b,'expected',a*b*t-D+5*qf,a*b*t,'observed',dict(ct),flush=True)
if __name__=='__main__':
    for P in [1009,1013]:projection(P)
    seed5()
    print('ALL_DECLARED_EXTENSION_CERTIFICATES_PASSED',flush=True)
