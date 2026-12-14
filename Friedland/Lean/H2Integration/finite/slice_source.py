#!/usr/bin/env python3
"""Exact reduced local verifier. No full original border or global Jacobian."""
import json, hashlib, sys
from pathlib import Path
from functools import lru_cache
import numpy as np
P=1009
class RNG:
    def __init__(self,s): self.s=s
    def draw(self,n):
        out=[]
        for _ in range(n):
            self.s=(1664525*self.s+1013904223)&0xffffffff
            out.append((self.s>>8)%P)
        return np.array(out,dtype=np.int64)

def rref(M,n):
    M=np.asarray(M,dtype=np.int64).copy(); p=[]
    for j in range(n):
        r=len(p); ix=np.flatnonzero(M[r:,j])
        if not len(ix): continue
        u=r+int(ix[0]); M[[r,u]]=M[[u,r]]
        M[r]=M[r]*pow(int(M[r,j]),-1,P)%P
        ids=np.flatnonzero(M[:,j]);ids=ids[ids!=r]
        M[ids]=(M[ids]-M[ids,j,None]*M[r])%P
        p.append(j)
    return M,p

def null(M,n):
    R,p=rref(np.array(M,dtype=np.int64).reshape(-1,n),n)
    free=[i for i in range(n) if i not in p]
    K=np.zeros((n,len(free)),dtype=np.int64)
    K[free,np.arange(len(free))]=1
    K[p,:]=(-R[:len(p),free])%P
    assert np.all(np.array(M).reshape(-1,n)@K%P==0)
    return K

def projection(v):
    pivot=0 if v[0] else 1
    if not v[pivot]: raise ValueError('zero private factor')
    tail=[1-pivot]+list(range(2,len(v)))
    Q=np.eye(len(v),dtype=np.int64)[tail]
    Q[:,pivot]=-v[tail]*pow(int(v[pivot]),-1,P)%P
    assert np.all(Q@v%P==0)
    return Q

def template(f,Y,Z,K):
    a=len(f);k=len(Y);h=Y.shape[1];H=h+2;N=sum(x.shape[1] for x in K);B=2*h+1
    X=f[:,:a]; ys=f[:,a:a+H];zs=f[:,a+H:]
    inv,p=rref(np.concatenate((X,np.eye(a,dtype=np.int64)),axis=1),a)
    if len(p)!=a: raise ValueError('singular first factors')
    inv=inv[:,a:];assert np.array_equal(X@inv%P,np.eye(a,dtype=np.int64))
    border=[(i,j) for i in range(h+1) for j in range(h+1) if i==0 or j==0]
    bi,bj=np.array(border).T
    transforms=[];pure=[];free_total=0
    for i in range(a):
        U,V=projection(ys[i]),projection(zs[i]); C=np.concatenate([X[i,t]*K[t]%P for t in range(a)],axis=1)
        def row(y,z):
            return np.concatenate((y[bi]*z[bj]%P,np.outer(y[1:],z[1:]).ravel()@C%P))
        M=np.array([row(U@ys[j]%P,V@zs[j]%P) for j in range(a) if j!=i],dtype=np.int64)
        R,p=rref(M,B);assert len(p)==min(B,a-1)
        free=[j for j in range(B) if j not in p];nf=len(free)
        # Each original private variable = F * free + G * core.
        F=np.zeros((B,nf),dtype=np.int64);G=np.zeros((B,N),dtype=np.int64)
        F[free,np.arange(nf)]=1;F[p,:]=-R[:len(p),free]%P;G[p,:]=-R[:len(p),B:]%P
        assert np.all(R[len(p):,:B]==0)
        pure.extend(R[len(p):,B:]);transforms.append((U,V,C,F,G,free_total,nf));free_total+=nf
    E=free_total; marks=[]
    for t in range(k):
        ymark=np.r_[0,0,Y[t]];zmark=np.r_[0,0,Z[t]]
        for arm in range(2):
            for ell in range(2):
                R=np.zeros(E+N,dtype=np.int64)
                for i,(U,V,C,F,G,off,nf) in enumerate(transforms):
                    y=U[:,ell] if arm==0 else U@ymark%P
                    z=V@zmark%P if arm==0 else V[:,ell]
                    s=inv[t,i];bvec=y[bi]*z[bj]%P
                    R[off:off+nf]=(s*(bvec@F%P))%P
                    R[E:]=(R[E:]+s*((bvec@G+np.outer(y[1:],z[1:]).ravel()@C)%P))%P
                marks.append(R)
    M=np.array(marks,dtype=np.int64).reshape(4*k,E+N)
    R,p=rref(M,E);assert len(p)==E and np.all(R[E:,:E]==0)
    S=np.concatenate((np.array(pure,dtype=np.int64).reshape(-1,N),R[E:,E:]),axis=0)
    return S,E

@lru_cache(None)
def packet_plan(i,j,b,n1,n0,d):
    if i+j==0:return (0,0,())
    best=None
    for x in range(i+1):
        for y in range(j+1):
            if not x+y or (i and not x):continue
            l=(x*n1+y*n0+d-1)//d
            if l>b:continue
            rec=packet_plan(i-x,j-y,b-l,n1,n0,d)
            if rec is None:continue
            cand=(max(l,rec[0]),l+rec[1],((x,y,l),)+rec[2])
            if best is None or cand[:2]<best[:2]:best=cand
    return best

def orbit_signature(columns,k):
    maps=[{}, {}, {}, {}]; out=[]
    for col in columns:
        for axis,v in enumerate(col):
            c=0 if v<k else axis+1
            if v not in maps[c]:maps[c][v]=len(maps[c])
            out.append((c,maps[c][v]))
    return tuple(out)

def check(c,mode):
    a,m,h,q,k,d,N=[c[x] for x in ('a','m','h','q','k','d','N')];H=h+2
    den=a+2*m-2; assert a*q+k==(a*m*m+den-1)//den and m==2*q+h
    assert q*d-N==(a*q+k)*den-a*m*m and d==a*(a-2*h-2)+4*k
    gen=RNG(c['seed'])
    if mode=='coordinate':Y=Z=np.eye(h,dtype=np.int64)[:k]
    else:Y=gen.draw(k*h).reshape(k,h);Z=gen.draw(k*h).reshape(k,h)
    K=[];active=[]
    for i in range(a):
        rows=[np.outer(Y[t],Z[t]).ravel()%P for t in range(k)]
        if i<k:
            for j in range(h):
                w=np.zeros((h,h),dtype=np.int64);w[j,:]=Z[i];rows.append(w.ravel())
                w=np.zeros((h,h),dtype=np.int64);w[:,j]=Y[i];rows.append(w.ravel())
        T=null(rows,h*h);assert T.shape[1]==h*h-k-(2*h-2 if i<k else 0);K.append(T)
        if mode=='coordinate':active.extend((i,int(j)//h,int(j)%h) for j in np.argmax(T,axis=0))
    offs=np.cumsum([0]+[x.shape[1] for x in K]);assert offs[-1]==N
    pool=[];es=[]
    for _ in range(c.get('templates',1)):
        S,E=template(gen.draw(a*(a+2*H)).reshape(a,a+2*H),Y,Z,K)
        assert S.shape==(d,N); assert len(rref(S,N)[1])==min(d,N)
        pool.append(S);es.append(E)
    if mode=='coordinate':
        W=c.get('weights',[h*h*i for i in range(a)]+[h*j for j in range(h)]+list(range(h)))
        order=sorted(range(N),key=lambda j:sum(W[t] for t in (active[j][0],a+active[j][1],a+h+active[j][2])))
        groups=[(order[j:j+d],1) for j in range(0,N,d)]
    else:
        if isinstance(c['groups'],list):g=[(x['slices'],x['templates']) for x in c['groups']]
        else:
            sol=packet_plan(k,a-k,q,h*h-k-2*h+2,h*h-k,d);i,j=0,k;g=[]
            for x,y,l in sol[2]:g.append((list(range(i,i+x))+list(range(j,j+y)),l));i+=x;j+=y
        groups=[([j for i in ss for j in range(offs[i],offs[i+1])],l) for ss,l in g]
    assert sum(l for _,l in groups)<=q
    seen=set(); checks=0
    for cols,l in groups:
        sig=orbit_signature([active[j] for j in cols],k) if mode=='coordinate' else tuple(cols)
        if '--all-groups' not in sys.argv and sig in seen:continue
        seen.add(sig);assert len(rref(np.concatenate(pool[:l],axis=0)[:,cols],len(cols))[1])==len(cols);checks+=1
    return dict(a=a,m=m,templates=len(pool),groups=len(groups),checked_groups=checks,old_border=4*a*(h+1),slice_border=2*h+1,coupling_border=max(es),coupling_rows=4*k,residual=d,N=N)

SOURCES=[('coordinate-core-torus-unification','0f4e05ca808cab0a26840831ba07f45af23315e8','coordinate'),('first-axis-core-packet-unification','977c5a011d0b616791e8111e83b9aef834512851','packet'),('literal-anchor-core-extension','a7cbfc3000679ae472fbd8bc0f05ae2ba39fc4cb',None)]
def main():
    cases=[]
    if '--sample' in sys.argv:cases=json.loads(Path(__file__).with_name('sample.json').read_text())
    else:
        base=Path(sys.argv[1]);
        for p,sha,mode in SOURCES:
            b=(base/p/'audit.json').read_bytes();assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==sha
            o=json.loads(b);cases.extend((c,mode or c['mode']) for c in o.get('profiles',o.get('passed')))
    results=[];fails=[]
    for c,mode in cases:
        try:
            x=check(c,mode);results.append(x);print('PASS',x,flush=True)
        except (AssertionError,ValueError) as e:
            fails.append([c['a'],c['m'],str(e)]);print('FAIL',fails[-1],flush=True)
    print(json.dumps(dict(passed=results,failed=fails),indent=2))
if __name__=='__main__':main()
