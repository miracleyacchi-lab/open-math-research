import numpy as np
from base import null,elim
from prior_rank import rank
P=1009

def ev(x,y,W):return np.outer(x,y).ravel()@W.T%P
def data(a,b,R,seed):
    rng=np.random.default_rng(seed);x=rng.integers(0,P,(R,a),dtype=np.int64);y=rng.integers(0,P,(R,b),dtype=np.int64)
    W=null([np.outer(xi,yi).ravel() for xi,yi in zip(x,y)])
    E=a*b-R;L=a+b-2;assert len(W)==E
    arm=[]
    for i in range(R):
        mat=np.array([ev(x[i],z,W) for z in np.eye(b,dtype=np.int64)]+[ev(z,y[i],W) for z in np.eye(a,dtype=np.int64)])
        _,piv=elim(mat.T);assert len(piv)==L
        arm.append(mat[piv])
    return x,y,W,arm
def scalar_bound(A,B,N,groups,h):
    D=A*B-N-sum(t*(t-1) for t in groups)-h
    upper=max([0]+[r*(A+B-r)-N-sum(t*t-max(2*t-r,0)**2//4-t for t in groups)-h*int(r>=2) for r in range(1,min(A,B)+1)])
    assert upper==max(0,D),(A,B,N,groups,h,D,upper)
    return max(0,D)
def literal(a,b,c,seed,dense=False):
    L=a+b-2;R=(a*b*c+L+c-1)//(L+c);E=a*b-R
    assert E==2*L-2
    x,y,W,U=data(a,b,R,seed)
    if R>=2*c:
        # All private width-one axes have zero kernel, extra labels radial only.
        for j in range(c):assert rank(np.concatenate(U[2*j:2*j+2],axis=0),P)==E
        return 0
    u=2*c-R;q=(L-2)//2
    assert u*L<=2*c
    # Each receiver entry is a tuple of source axes, empty if surplus; actual z=e_j - lambda*sum.
    plan=[(s,) for s in range(u) for j in range(q)]
    bridges=0
    if L%2:
        for s in range(0,u-1,2):plan.append((s,s+1));bridges+=1
        if u%2:plan.append((u-1,))
    assert len(plan)<=c-u
    plan += [()]*(c-u-len(plan))
    Z=np.zeros((R,c),np.int64)
    for s in range(u): Z[s,s]=1
    rows=[]
    for s in range(u):
        B=np.zeros((L,u*E),np.int64);B[:,s*E:(s+1)*E]=U[s];rows.extend(B)
    for j,src in enumerate(plan):
        i=u+2*j; k=i+1; Z[i:k+1,u+j]=1
        for s in src:Z[i,s]=-1;Z[k,s]=-2
        # Exact private H_j elimination at literal z, not a surrogate graph matrix.
        private=np.concatenate([U[i],U[k]],axis=0)
        K=null(private.T);assert len(K)==2 and rank(private,P)==E
        M=np.concatenate([np.einsum('i,jk->jik',Z[v,:u],U[v]).reshape(L,u*E) for v in (i,k)])
        rows.extend(K@M%P)
    reduced=rank(np.array(rows,np.int64),P)
    assert reduced==u*E,(a,b,c,u,reduced,u*E)
    if dense:
        full=np.concatenate([np.einsum('i,jk->jik',Z[v],U[v]).reshape(L,c*E) for v in range(R)])
        assert rank(full,P)==c*E
    return bridges
def positive(a,b,R,J,g,H,seed):
    L=a+b-2;E=a*b-R;t=2;s=1;M=1+2*J;d=J+1
    K=E-2*L+2;assert K>=2*g+H
    assert scalar_bound(a-2,b-2,R-2,[2]*g,H)==K-2*g-H
    target=scalar_bound(a-1,b-1,R-1,[2]*J,0)+J*(K-2*g-H)
    x,y,W,U=data(a,b,R,seed)
    Z=np.zeros((M,d),np.int64);Z[0,0]=1;rows=[]
    for j in range(J):
        i=1+2*j;Z[i:i+2,j+1]=1;Z[i:i+2,0]=[-1,-2]
    for i in range(M):rows.extend(np.einsum('i,jk->jik',Z[i],U[i]).reshape(L,d*E))
    for j in range(J):
        for l in range(g+H):
            i=M+2*l;k=i+1
            for p,q in [(i,k),(k,i)] if l<g else [(i,k)]:
                rr=np.zeros(d*E,np.int64);rr[(j+1)*E:(j+2)*E]=ev(x[p],y[q],W);rows.append(rr)
    got=d*E-rank(np.array(rows),P)
    assert got==target,(a,b,R,J,g,H,K,got,target)
    print('positive receiver kernel',a,b,R,'width',d,'owners',M,'original K',K,'remaining per receiver',K-2*g-H,'corank',got,'seed',seed,flush=True)
if __name__=='__main__':
    # exact original H3 literal examples including all attainable parities
    cases=[(5,5,6),(5,6,7),(5,8,11),(5,10,14),(6,6,9),(6,6,10),(6,7,12),(6,8,14),(7,11,25),(7,12,28),(8,11,32)]
    cases=[(a,b,c) for a,b,c in cases if (a*b*c+a+b+c-3)//(a+b+c-2)==a*b-2*(a+b-2)+2]
    for a,b,c in cases:
        for attempt in range(5):
            seed=8000+100*a+10*b+c+1000*attempt
            try:
                bridges=literal(a,b,c,seed,dense=a*b*c<=650)
                print('original boundary full rank',a,b,c,'bridges',bridges,'seed',seed,flush=True);break
            except AssertionError as exc:
                print('finite-field seed failure',a,b,c,seed,str(exc),flush=True)
        else:raise AssertionError((a,b,c))
    # Sender width exceeds a, total owner labels exceed b, original receiver kernel positive.
    for R,J,g,H in [(33,5,0,1),(33,7,0,1),(32,7,1,0),(31,7,1,1),(31,7,1,0)]:
        positive(6,10,R,J,g,H,3300+R+J+g+H)
    from collections import Counter
    cnt=Counter()
    for a in range(4,75):
      for b in range(a,151):
        L=a+b-2;R=a*b-2*L+2
        # The exact ceiling condition gives c in ((R-1)L/(E+1), R L/E].
        E=2*L-2
        lo=max(b+1,((R-1)*L)//(E+1)+1);hi=min((a-1)*(b-1)-1,R*L//E)
        for c in range(lo,hi+1):
          assert (a*b*c+L+c-1)//(L+c)==R and a>=5
          u=2*c-R
          if u>0:
            assert u*L<=2*c
            q=(L-2)//2;required=u*q+((u+1)//2 if L%2 else 0)
            assert required<=c-u
            assert scalar_bound(a-1,b-1,R-1,[2]*q,0)==L-2-2*q
            if L%2:assert R-2>=L-1 and R-1+q>=2*(L-2)
          cnt[L%2,u%2,u>0]+=1
    print('symbolic arithmetic cross-check',sum(cnt.values()),dict(cnt),flush=True)
