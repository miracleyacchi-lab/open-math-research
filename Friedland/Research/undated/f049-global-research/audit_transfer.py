"""Independent projection/pure-relation audit and general screen."""
from verify_F049 import *
import contextlib,io

def audit(a,b,c,r,p,seed,sizes=None):
    X,Y,B,P,N=factor_data(a,b,r,p,seed);d=a*b-r;s=a+b-2
    if sizes is None:
        m,t=divmod(r,c);sizes=[m]*(c-t)+[m+1]*t
    G=[];start=0;Z0=np.zeros((r,c),np.int64)
    for h,k in enumerate(sizes):
        G.append(list(range(start,start+k)));Z0[G[-1],h]=1;start+=k
    rng=np.random.default_rng(seed+9);W=rng.integers(0,p,(r,c),dtype=np.int64);R,M,L=projected(P,G,W,p)
    P0=reduced(P,Z0,p);P1=reduced(P,W,p);K0=null(P0,p);L0=null(P0.T,p)
    rr0=rank(L0.T@P1%p@K0%p,p);assert rr0==rank(R,p)
    Ds=[d-k*s+k*(k-1) for k in sizes];assert [A.shape[1] for A in M]==[max(D,0) for D in Ds]
    assert [A.shape[1] for A in L]==[k*(k-1)+max(-D,0) for k,D in zip(sizes,Ds)]
    rows=[]
    for g,I in enumerate(G):
        rel=[]
        for ii,i in enumerate(I):
            for jj,j in enumerate(I):
                if i==j:continue
                ev=(X[i,:,None]*Y[j,None,:]).ravel()@B%p
                _,pi=rr(P[i],p);_,pj=rr(P[j],p);vi=ev[pi];vj=ev[pj]
                assert np.array_equal(vi@P[i]%p,ev) and np.array_equal(vj@P[j]%p,ev)
                row=np.zeros((len(I),s),np.int64);row[ii]=vi;row[jj]=-vj;rel.append(row.ravel())
                rows.append(np.concatenate([((int(W[i,h])-int(W[j,h]))*ev@M[h])%p for h in range(c)]))
        if rel:
            rel=np.array(rel);assert rank(rel,p)==len(I)*(len(I)-1);assert np.all(rel@np.vstack([P[i] for i in I])%p==0)
        # Hidden surplus from quotient evaluation of external labels, calculated independently.
        XA=null(X[I].reshape(len(I),a),p);YB=null(Y[I].reshape(len(I),b),p)
        outside=[i for i in range(r) if i not in I]
        OX=X[outside]@XA%p;OY=Y[outside]@YB%p
        O=(OX[:,:,None]*OY[:,None,:]).reshape(len(outside),XA.shape[1]*YB.shape[1])%p
        assert len(outside)-rank(O,p)==max(0,-Ds[g])
    pure=rank(np.array(rows).reshape(len(rows),R.shape[1]),p) if R.shape[1] else 0
    assert pure<=rr0
    print(f'AUDIT {a}x{b}x{c} r={r} p={p} grouping={sizes} pure_projected={pure} full_projected={rr0}/{R.shape[1]} surplus_recovered={rr0-pure}',flush=True)
    return rr0,pure,R.shape[1]

if __name__=='__main__':
    for p in (1009,1013):
        for a,b,c in [(4,4,6),(5,8,8),(6,6,14),(6,6,20),(6,9,13),(7,7,9),(3,3,3)]:
            D=a+b+c-2;r=(a*b*c+D-1)//D;audit(a,b,c,r,p,9000+p+a*b*c)
        audit(5,6,8,13,p,805+p,[3,0,2,1,2,2,1,2])
        audit(5,6,8,15,p,809+p,[4,0,0,3,2,2,2,2])
    # Screen a diverse set of overcovered and nonovercovered balanced initial groupings.
    cases=[]
    for a in range(4,11):
        for b in range(a, min(a+5,14)):
            for c in range(b,min((a-1)*(b-1),50)+1):
                D=a+b+c-2;r=(a*b*c+D-1)//D
                if a*b*c>4000:continue
                cases.append((a,b,c,r))
    rng=np.random.default_rng(4901);ids=rng.choice(len(cases),size=min(120,len(cases)),replace=False);full=0;fail=[];neg=0;strict=0
    for i in ids:
        a,b,c,r=cases[i];p=1009
        m,t=divmod(r,c);d=a*b-r;s=a+b-2;ds=[d-j*s+j*(j-1) for j in [m]*(c-t)+[m+1]*t]
        if min(ds)<0:neg+=1
        buf=io.StringIO()
        with contextlib.redirect_stdout(buf):ok,rr0,delta,pure=transfer_case(a,b,c,r,p,55500+a*b*c,tries=3)
        print(buf.getvalue().strip(),flush=True)
        if ok:
            full+=1
            if min(ds)<0 and pure<delta:strict+=1
        else:fail.append((a,b,c,r,rr0,delta))
    print('SCREEN',len(ids),'full',full,'overcovered',neg,'overcovered_pure_count_insufficient_recovered',strict,'FAILURES',fail,flush=True)
