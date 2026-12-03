"""Exact modular tests, no network. Elimination reused from prior base.py."""
import argparse,json
from pathlib import Path
import numpy as np
from base import rank,null,scalar,evalrow,literal

def quotient(X,Y,T,p):
    P=null(X[T],p); Q=null(Y[T],p)
    assert P.shape[1]==X.shape[1]-len(T) and Q.shape[1]==Y.shape[1]-len(T)
    return P,Q

def ev(P,Q,x,y,p):return np.outer(x@P%p,y@Q%p).ravel()
def markers(T,A,C):
    L=max(A+C,2 if A else 0); assert L<=len(T)
    return [(T[(j+1)%L],T[j]) for j in range(A)],T[A] if C else None

def local_case(k,pdim,prime,seed):
    qdim=2*k-pdim; delta=max(pdim,qdim); n=k+1; a=2*n+4; b=a+6
    r=(a-n)*(b-n)+n-delta
    G=[list(range(n)),list(range(n,2*n)),list(range(2*n,2*n+k+1))]; O=[[],[]];cursor=2*n+k+1
    for h,d in enumerate((pdim,qdim)):
        for _ in range((delta-d)//2):
            G.append([cursor,cursor+1]);O[h].append(len(G)-1);cursor+=2
    assert cursor<=r
    A=pdim//2;B=qdim//2;C=pdim%2;assert A+B+C==k
    for h,amount in enumerate((A,B)):
        L=max(amount+C,2 if amount else 0)
        assert a-n>=max(L+1,3 if C else 2) and (a-n)//2*((b-n-L-2)//2)>=len(O[h])
    rng=np.random.default_rng(seed);root,*leaves=G[2]
    pa,ca=markers(G[1],A,C);pb,cb=markers(G[0],B,C)
    nearx={};neary={}
    for j,(ix,iy) in zip(leaves[:A],pa):nearx[j]=ix;neary[j]=iy
    for j,(ix,iy) in zip(leaves[A:A+B],pb):nearx[j]=iy;neary[j]=ix
    if C:nearx[leaves[-1]]=cb;neary[leaves[-1]]=ca
    def system(X,Y,h,P,Q):
        R=scalar(X@P%prime,Y@Q%prime)[[i for i in range(r) if i not in G[h]]]
        return np.vstack([R,*[ev(P,Q,X[i],Y[j],prime) for g in O[h] for i in G[g] for j in G[g] if i!=j]])
    def cross(X,Y,P,Q):return np.vstack([ev(P,Q,X[i],Y[j],prime) for leaf in leaves for i,j in ((root,leaf),(leaf,root))])
    for attempt in range(1,10):
        X=rng.integers(0,prime,(r,a),dtype=np.int64);Y=rng.integers(0,prime,(r,b),dtype=np.int64)
        U=rng.integers(0,prime,(k,a),dtype=np.int64);V=rng.integers(0,prime,(k,b),dtype=np.int64)
        PP=[quotient(X,Y,G[h],prime) for h in (0,1)]
        X0=X.copy();Y0=Y.copy()
        for j in leaves:X0[j]=X[nearx[j]];Y0[j]=Y[neary[j]]
        Ks=[];es=[]
        for h in (0,1):
            P,Q=PP[h];Xm=X0.copy();Ym=Y0.copy()
            for i,j in enumerate(leaves):
                if nearx[j] in G[h]:Xm[j]=U[i]
                if neary[j] in G[h]:Ym[j]=V[i]
            H=null(system(Xm,Ym,h,P,Q),prime);Ks.append(H);es.append(cross(X0,Y0,P,Q))
        if [H.shape[1] for H in Ks]!=[pdim,qdim]:continue
        S=np.hstack([E@H%prime for E,H in zip(es,Ks)])
        if rank(S,prime)==2*k:break
    else:raise AssertionError(('limit failed',k,pdim,prime))
    owned=[]
    for j in range(k):owned.extend([0,0] if j<A else [1,1] if j<A+B else [0,1])
    for z,h in enumerate(owned):assert not np.any(S[z,:pdim] if h==1 else S[z,pdim:])
    for h,d in enumerate((pdim,qdim)):assert rank((es[h]@Ks[h]%prime)[np.array(owned)==h],prime)==d
    good=[]
    for epsilon in (1,2,3):
        Xe=X0.copy();Ye=Y0.copy()
        for i,j in enumerate(leaves):Xe[j]=(X0[j]+epsilon*U[i])%prime;Ye[j]=(Y0[j]+epsilon*V[i])%prime
        cols=[]
        for h in (0,1):
            P,Q=PP[h];H=null(system(Xe,Ye,h,P,Q),prime)
            if H.shape[1]!=(pdim,qdim)[h]:break
            cols.append(cross(Xe,Ye,P,Q)@H%prime)
        if len(cols)==2 and rank(np.hstack(cols),prime)==2*k:good.append(epsilon)
    assert good
    print('LOCAL',json.dumps(dict(k=k,p=pdim,q=qdim,field=prime,shape=[a,b],r=r,ordinary=[len(z) for z in O],limit_rank=2*k,offblock_zero=True,eps=good,attempt=attempt)),flush=True)

def plan(a,b):
    s=a+b-2;r=(a-3)*(b-3);assert s%2==1 and r%(3*(s-1))==0
    l=r//(3*(s-1));c=l*s;D2=3*l;T3=(s-3)*l;assert 8<=a<=b-4 and b<=c<=(a-1)*(b-1) and l>=1
    G=[];k=0
    for m in [2]*D2+[3]*T3:G.append(list(range(k,k+m)));k+=m
    assert k==r
    pairs=[(D2+2*i,D2+2*i+1) for i in range(T3//2)];dest={}
    for i,(h,k) in enumerate(pairs):
        x,y=pairs[(i+1)%len(pairs)];dest[x,0]=(h,k);dest[y,1]=(h,)
    for i in range(D2):dest[i,0]=((i+1)%D2,)
    four=[k for h,k in pairs];two=[h for h,k in pairs];u=(s-3)//2
    assert len(four)==len(two)==l*u
    xcount=[u//3+(j%3<u%3) for j in range(D2)];ix=iy=0
    for h,x in enumerate(xcount):
        y=u-2*x;assert y>=0
        for g in four[ix:ix+x]:dest[g,0]=(h,)
        for g in two[iy:iy+y]:dest[g,1]=(h,)
        ix+=x;iy+=y
        bins=[0,0]
        for w in [3]*x+[2]*(y+1):bins[bins.index(min(bins))]+=w
        assert max(bins)<=b-2 and a-2>=6
    assert ix==len(four) and iy==len(two)
    assert set(dest)=={(g,j) for g,I in enumerate(G) for j in range(len(I)-1)}
    Bcount=[0]*c
    for (g,j),H in dest.items():
        assert g not in H
        cap=2*(len(G[g])-j-1)
        if len(H)==2:assert cap==4;Bcount[H[0]]+=1;Bcount[H[1]]+=3
        else:Bcount[H[0]]+=cap
    Q=[(a-len(I))*(b-len(I))-(r-len(I)) for I in G];assert Q==Bcount
    return G,dest,r,c,Q

def group_kernels(X,Y,G,p,Q):
    assert rank(scalar(X,Y),p)==len(X)
    out=[]
    for g,I in enumerate(G):
        P,R=quotient(X,Y,I,p);Xq=X@P%p;Yq=Y@R%p;H=null(scalar(Xq,Yq),p)
        if H.shape[1]!=Q[g]:return None
        out.append((Xq,Yq,H))
    return out

def projected(G,dest,K,Q,p,tau=None):
    off=np.cumsum([0]+Q);rows=[]
    for g,I in enumerate(G):
        for j,i in enumerate(I):
            for k in range(j+1,len(I)):
                ell=I[k];weights={h:1 for h in dest[g,j]}
                if tau is not None and (g,k) in dest:
                    for h in dest[g,k]:weights[h]=(weights.get(h,0)-pow(tau,k-j,p))%p
                for i1,j1 in ((i,ell),(ell,i)):
                    row=np.zeros(off[-1],np.int64)
                    for h,w in weights.items():
                        Xq,Yq,H=K[h];row[off[h]:off[h+1]]=w*(evalrow(Xq[i1],Yq[j1])@H%p)%p
                    rows.append(row)
    return np.array(rows,np.int64)

def global_case(a,b,prime,seed,do_literal=False):
    G,dest,r,c,Q=plan(a,b);rng=np.random.default_rng(seed);D=sum(Q)
    for attempt in range(1,8):
        X=rng.integers(0,prime,(r,a),dtype=np.int64);Y=rng.integers(0,prime,(r,b),dtype=np.int64)
        K=group_kernels(X,Y,G,prime,Q)
        if K is None:continue
        S=projected(G,dest,K,Q,prime)
        if rank(S,prime)!=D:continue
        for tau in (1,2,3,4,5):
            S1=projected(G,dest,K,Q,prime,tau)
            if rank(S1,prime)==D:break
        else:continue
        break
    else:raise AssertionError(('global fail',a,b,prime))
    Z0=np.zeros((r,c),np.int64);Z1=Z0.copy()
    for g,I in enumerate(G):
        Z0[I,g]=1
        for j,i in enumerate(I[:-1]):Z1[i,list(dest[g,j])]=pow(tau,j,prime)
    fn=Path(__file__).parent/f'witness_{a}_{b}_{c}_{prime}.npz';np.savez_compressed(fn,X=X,Y=Y,Z0=Z0,Z1=Z1,p=prime)
    print('GLOBAL',json.dumps(dict(shape=[a,b,c],r=r,field=prime,deficit=D,limit_rank=rank(S,prime),actual_projected_rank=rank(S1,prime),tau=tau,mixed_1_3=sum(len(v)==2 for v in dest.values()),attempt=attempt,certificate=fn.name)),flush=True)
    if do_literal:
        for eps in (1,2,3):
            Z=(Z0+eps*Z1)%prime;got=literal(X,Y,Z,prime);print('LITERAL',a,b,c,prime,eps,got,flush=True)
            if got==a*b*c:
                np.savez_compressed(Path(__file__).parent/f'literal_{a}_{b}_{c}_{prime}.npz',X=X,Y=Y,Z=Z,p=prime);break
        else:raise AssertionError('literal failed')

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('mode',choices=['local','global','literal','arithmetic']);args=ap.parse_args()
    if args.mode=='local':
        count=0
        for prime in (1009,1013):
            for k,pdim in [(2,1),(2,2),(3,1),(3,2),(3,3),(4,1),(4,2),(4,3),(4,4),(5,3),(5,4),(5,5)]:
                local_case(k,pdim,prime,20261203+prime*101+k*100+pdim);count+=1
        print('LOCAL_DONE',count)
    elif args.mode in ('global','literal'):
        count=0
        for prime in (1009,1013):
            for a,b in ([(8,15),(12,27)] if args.mode=='global' else [(8,15)]):
                global_case(a,b,prime,20261203+prime*101+a*100+b,args.mode=='literal');count+=1
        print('GLOBAL_DONE',count)
    else:
        count=0;cases=[]
        for a in range(8,51):
            for b in range(a+4,501):
                s=a+b-2;r=(a-3)*(b-3)
                if s%2!=1 or r%(3*(s-1)):continue
                l=r//(3*(s-1));c=l*s
                if l and b<=c<=(a-1)*(b-1):plan(a,b);count+=1;cases.append([a,b,c,r])
        for l in range(2,10002):
            a=3*l+4;b=9*l*l+12*l+3;s=a+b-2;r=(a-3)*(b-3);c=l*s
            assert s%2 and r==3*(s-1)*l and b>=a+4 and b<=c<=(a-1)*(b-1)
            u=(s-3)//2;assert u-2*((u+2)//3)>=0 and a-2>=6 and s+2<=2*(b-2)
        print('FINITE_PLANS',count,'PARAMETRIC_ARITHMETIC',10000,'FIRST',cases[:5])
