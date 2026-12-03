"""Perfect-band construction with two growing internally supplied cycles."""
import numpy as np
from base import rank, literal
from verify import groups,qdim,kernels,projected

def plan(a,b):
    s=a+b-2;r=(a-3)*(b-3)-1
    assert a>=8 and b>=a+4 and s%4==2 and r%(3*s-2)==0
    l=r//(3*s-2);c=l*s;u=(s-2)//4;t=u*l;L=(a-3)//2;W=b-5
    assert l>=1 and b<=c<=(a-1)*(b-1) and t>=5 and L>=2 and W>=4
    assert t-5<=(L-2)*(W//3)+2*((W-4)//3) and 3*u+5<=2*(b-2)
    G=groups([2]*(2*l)+[3]*(4*t));assert len(G)==c and sum(map(len,G))==r
    U=list(range(2*l,2*l+2*t));V=list(range(2*l+2*t,2*l+4*t));O={};M={}
    for C in (U[:t],U[t:]):
        for j,g in enumerate(C):M[g,1]=(C[(j+2)%t],C[(j+3)%t])
    for i,(g,h) in enumerate(zip(U,V)):
        O[h,1]=g;O[g,0]=h;O[h,0]=i//u
    for i in range(2*l):O[i,0]=(i+1)%(2*l)
    assert set(O).isdisjoint(M) and set(O)|set(M)=={(g,j) for g,I in enumerate(G) for j in range(len(I)-1)}
    B=[0]*c
    for (g,j),h in O.items():assert g!=h;B[h]+=2*(len(G[g])-1-j)
    for (g,j),(h,k) in M.items():assert g not in (h,k);B[h]+=1;B[k]+=1
    assert B==[qdim(a,b,r,len(I)) for I in G] and r*(a+b+c-2)==a*b*c
    return G,O,M,r,c,t

def run(a,b,p):
    G,O,M,r,c,t=plan(a,b);rng=np.random.default_rng(20261203+a*101+b*11+p)
    for attempt in range(1,10):
        X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
        K=kernels(X,Y,G,p)
        if K is None:continue
        S,d=projected(G,O,M,K,p)
        if rank(S,p)!=d:continue
        for tau in (1,2,3,4,5):
            A,_=projected(G,O,M,K,p,tau)
            if rank(A,p)==d:break
        else:continue
        break
    else:raise AssertionError(('cycle failure',a,b,p))
    Z0=np.zeros((r,c),np.int64);Z1=Z0.copy()
    for g,I in enumerate(G):Z0[I,g]=1
    for (g,j),h in O.items():Z1[G[g][j],h]=pow(tau,j,p)
    for (g,j),H in M.items():Z1[G[g][j],list(H)]=pow(tau,j,p)
    fn=f'cycle_{a}_{b}_{c}_{p}.npz';np.savez_compressed(fn,X=X,Y=Y,Z0=Z0,Z1=Z1,p=p)
    print('CYCLE_GLOBAL',dict(shape=(a,b,c),r=r,prime=p,cycle_length=t,corank0=d,rank_actual=rank(A,p),rank_limit=rank(S,p),tau=tau,attempt=attempt,certificate=fn),flush=True)
    if a==8:
        for eps in (1,2,3):
            Z=(Z0+eps*Z1)%p;got=literal(X,Y,Z,p)
            print('CYCLE_LITERAL',a,b,c,p,eps,got,flush=True)
            if got==a*b*c:
                np.savez_compressed(f'cycle_literal_{a}_{b}_{c}_{p}.npz',X=X,Y=Y,Z=Z,p=p);break
        else:raise AssertionError('literal failure')

if __name__=='__main__':
    count=0
    for a in range(8,65):
        for b in range(a+4,400):
            s=a+b-2;r=(a-3)*(b-3)-1
            if s%4!=2 or r%(3*s-2):continue
            l=r//(3*s-2);c=l*s;u=(s-2)//4;t=u*l;L=(a-3)//2;W=b-5
            if l>=1 and b<=c<=(a-1)*(b-1) and t>=5 and L>=2 and W>=4 and t-5<=(L-2)*(W//3)+2*((W-4)//3) and 3*u+5<=2*(b-2):plan(a,b);count+=1
    for l in range(2,20002,2):
        a=3*l+4;b=(l+1)*(9*l+4);s=a+b-2;r=(a-3)*(b-3)-1;c=l*s;u=(s-2)//4;t=u*l;L=(a-3)//2;W=b-5
        assert r==(3*s-2)*l and s%4==2 and l>=1 and b>=a+14 and b<=c<=(a-1)*(b-1) and t>=5 and L>=2 and W>=4
        assert t-5<=(L-2)*(W//3)+2*((W-4)//3) and 3*u+5<=2*(b-2)
    print('CYCLE_ARITHMETIC',count,10000,flush=True)
    for p in (1009,1013):
        run(8,16,p);run(12,28,p)
    print('CYCLE_DONE',4,flush=True)
