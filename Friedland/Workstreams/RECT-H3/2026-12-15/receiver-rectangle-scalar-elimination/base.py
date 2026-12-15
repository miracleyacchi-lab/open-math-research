import numpy as np
from random import Random
from prior_rank import rank
P=1009
def null(A):
    A=np.array(A,dtype=np.int64,copy=True)%P
    n,m=A.shape;r=0;piv=[]
    for j in range(m):
        ix=np.flatnonzero(A[r:,j])
        if not len(ix):continue
        i=r+int(ix[0]);A[[r,i]]=A[[i,r]];A[r]=A[r]*pow(int(A[r,j]),-1,P)%P
        d=A[:,j].copy();d[r]=0;A=(A-d[:,None]*A[r,None,:])%P;piv.append(j);r+=1
        if r==n:break
    free=[j for j in range(m) if j not in piv]
    B=np.zeros((len(free),m),dtype=np.int64)
    for k,j in enumerate(free):
        B[k,j]=1;B[k,piv]=-A[:r,j]%P
    return B
def primal(a,b,R,ts,assign,seed,actual=True):
    # assign[j][i] sends the i-th owner in receiver j to sender index, or None
    ydim=len(ts);m=sum(ts);E=a*b-R;L=a+b-2
    rng=np.random.default_rng(seed)
    x=rng.integers(0,P,(R,a),dtype=np.int64)
    y=rng.integers(0,P,(R,b),dtype=np.int64)
    IA=np.eye(a,dtype=np.int64);IB=np.eye(b,dtype=np.int64)
    W=null([np.outer(xi,yi).ravel() for xi,yi in zip(x,y)])
    assert len(W)==E and E>=L
    u=[]
    for i in range(m):
        M=np.array([np.outer(x[i],v).ravel() for v in IB]+[np.outer(v,y[i]).ravel() for v in IA])@W.T%P
        # independent original evaluation constraints
        from_indices=rank(M,P)
        assert from_indices==L
        _,piv=elim(M.T)
        u.append(M[piv])
    gr=[];idx=0
    for t in ts:
        gr.append(list(range(idx,idx+t)));idx+=t
    D=[]
    for j,ids in enumerate(gr):
        d=null(np.concatenate([u[i] for i in ids],axis=0))
        assert len(d)==max(0,E-ts[j]*L+ts[j]*(ts[j]-1))
        D.append(d)
    offsets=np.cumsum([0]+[len(d) for d in D])
    A=[];Z=np.zeros((m,ydim),np.int64)
    for j,ids in enumerate(gr):
        Z[ids,j]=1
        for p,i in enumerate(ids):
            s=assign[j][p]
            if s is not None and s!=j:Z[i,s]=(p+1)*13%P
        for p,i in enumerate(ids):
            for q,k in enumerate(ids):
                if p==q:continue
                out=np.zeros(offsets[-1],np.int64)
                v=np.outer(x[i],y[k]).ravel()@W.T%P
                for owner,sgn in [(p,1),(q,-1)]:
                    s=assign[j][owner]
                    if s is not None and s!=j:
                        out[offsets[s]:offsets[s+1]]=(out[offsets[s]:offsets[s+1]]+sgn*(owner+1)*(D[s]@v))%P
                A.append(out)
    g=rank(np.array(A).reshape((len(A),offsets[-1])),P) if A and offsets[-1] else 0
    bound=offsets[-1]-g
    if actual:
        mat=np.concatenate([np.einsum('i,jk->jik',Z[i],u[i]).reshape((-1,ydim*E)) for i in range(m)],axis=0)
        cor=ydim*E-rank(mat,P)
        assert cor<=bound,(a,b,R,ts,assign,bound,cor)
    return bound,g
def elim(M):
    M=np.array(M,dtype=np.int64,copy=True)%P
    n,m=M.shape;r=0;piv=[]
    for j in range(m):
        ix=np.flatnonzero(M[r:,j])
        if not len(ix):continue
        i=r+int(ix[0]);M[[r,i]]=M[[i,r]];M[r]=M[r]*pow(int(M[r,j]),-1,P)%P
        c=M[:,j].copy();c[r]=0;M=(M-c[:,None]*M[r,None,:])%P;piv.append(j);r+=1
        if r==n:break
    return M,piv

def assign_gate(a,b,R,ts,ro,so):
    # Sequentially fill demands by ordered stars. Unused last owner in a row may
    # be assigned None; complete receivers can wrap across different groups.
    L=a+b-2;E=a*b-R;c=len(ts)
    ds=[max(0,E-t*L+t*(t-1)) for t in ts]
    ass=[[None]*t for t in ts]; left=ds.copy()
    tests=[{} for _ in ts]
    p=0
    for j in ro:
        for h in range(ts[j]-1):
            while p<c and left[so[p]]==0:p+=1
            if p==c:break
            s=so[p]
            if s==j:return None
            w=2*(ts[j]-1-h)
            ass[j][h]=s
            tests[s][j]=tests[s].get(j,0)+min(w,left[s])
            left[s]-=min(w,left[s])
    if any(left):return None
    # Those receivers where that source receives actual rows admit disjoint
    # square packing via coordinate grid bins of varying sizes. Use simple
    # sufficient row-strips or column-strips, or exact small square placements.
    for s,dd in enumerate(tests):
        A=a-ts[s];B=b-ts[s]
        sizes=[ts[j] for j in dd]
        if sizes and (max(sizes)>min(A,B) or not pack(A,B,sizes)):return None
    # Validate block upper triangular order and claimed counts (including same-source edges).
    pos={s:p for p,s in enumerate(so)}
    for j,t in enumerate(ts):
        active=[pos[s] for s in ass[j] if s is not None]
        assert active==sorted(active)
    return ass

def pack(A,B,sizes):
    # Shelves: horizontal or vertical strips; each square gets a unique
    # rectangle, hence diagonal and selected cross products all distinct.
    sizes=sorted(sizes,reverse=True)
    for X,Y in ((A,B),(B,A)):
        bins=[]
        for t in sizes:
            for k,(height,width) in enumerate(bins):
                if width+t<=Y:
                    bins[k]=(height,width+t);break
            else:bins.append((t,t))
        if sum(h for h,w in bins)<=X:return True
    return False

def gate(a,b,c,attempts=12):
    L=a+b-2;n=(a*b*c+L+c-1)//(L+c);E=a*b-n;k,r=divmod(n,c)
    if k<1 or E<L or k+1>min(a,b):return None
    if r==0 and 2*k<=min(a,b):
        return n,[k]*c,[[(j+1)%c]*k for j in range(c)]
    if E<=k*L and 2*k<=min(a,b):
        return None # uniform subset gate separately
    ts=[k]*(c-r)+[k+1]*r
    if sum(max(0,E-t*L+t*(t-1)) for t in ts)>sum(t*(t-1) for t in ts):return None
    rng=Random((a*100000+b*1000+c)*19)
    for i in range(attempts):
        so=list(range(c))
        if i>=4:rng.shuffle(so)
        if i==0:ro=list(range(c//2,c))+list(range(c//2))
        elif i==1:ro=list(reversed(range(c)))
        elif i==2:ro=list(range(c-r,c))+list(range(c-r))
        else:
            ro=list(range(c));rng.shuffle(ro)
        asn=assign_gate(a,b,n,ts,ro,so)
        if asn is not None:return n,ts,asn
    return None

def main():
    rng=Random(1436);control=[]
    for a in range(4,12):
     for b in range(a,14):
      for k in range(2,a//2+1):
       for c in range(2,10):
        for h in (-3,-1,0,1,3):
         R=a*b-k*(a+b-2)-h
         if R>=k*c and R<=a*b and (a*b-R)>=a+b-2 and c*(a*b-R)<=850:
          control.append((a,b,R,k,c))
    rng.shuffle(control);nctrl=0
    for z,(a,b,R,k,c) in enumerate(control[:100]):
        d,g=primal(a,b,R,[k]*c,[[(j+1)%c]*k for j in range(c)],z+199)
        assert d==c*max(0,a*b-R-k*(a+b-2)),(a,b,R,k,c,d)
        nctrl+=1
    print('uniform actual mixed controls',nctrl,flush=True)
    # arithmetic census: uniform subset gate in all strict formats
    counts=div=boundary=0;ks={}
    for a in range(4,33):
     for b in range(a,61):
      for c in range(b+1,min((a-1)*(b-1),401)):
        L=a+b-2;n=(a*b*c+L+c-1)//(L+c);E=a*b-n;k,r=divmod(n,c)
        if E<=k*L and 2*k<=a and k>=1:
          counts+=1;div+=r==0;boundary+=E==k*L;ks[k]=ks.get(k,0)+1
    print('uniform subset sufficient gate',counts,'n divisible c',div,'E=kL',boundary,'by k',ks,flush=True)
    # Smaller search for shared receiving examples where the uniform gate fails.
    found=[];exam=0
    for a in range(4,19):
     for b in range(a,26):
      for c in range(b+1,min((a-1)*(b-1),101)):
        L=a+b-2;n=(a*b*c+L+c-1)//(L+c);E=a*b-n;k,r=divmod(n,c)
        if k<2 or r==0 or E<=k*L or 2*k>a:continue
        exam+=1;gg=gate(a,b,c,attempts=16)
        if gg:
            found.append((a,b,c,gg))
    print('nonuniform shared receiving arithmetic',exam,'passed',len(found),flush=True)
    print('first nonuniform cases',[(a,b,c,n, a*b-n-(n//c)*(a+b-2)) for a,b,c,(n,t,ass) in found[:20]],flush=True)
    done=0
    for a,b,c,(n,ts,ass) in found:
        if c*(a*b-n)>1200:continue
        bound,g=primal(a,b,n,ts,ass,18782+done)
        assert bound==0,(a,b,c,bound)
        done+=1
        if done>=12:break
    print('nonuniform actual full controls',done,flush=True)
if __name__=='__main__':main()
