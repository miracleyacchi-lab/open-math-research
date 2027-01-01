# Independent exact fixed-gap audit: (3,5,11,13), r74
2027-01-01. Source /tmp/aop-3-5-11-13-exact-gap-P4D4Gp.zip SHA325eb0a4988e6ea42c3582875ff90e2f1589abbddc34afc6ea6ecc95ceea95aa, PROOF SHA d8b50e86d65eab234f370e2e8d472174fd771edda2998c163c84213caab12411. All six source manifest files verified. PASS independent exact physical rank and actual all-rank fixed-format conclusion, not full AOP, no Lean. No additional seed/search or giant raw matrix. Read-only environment; fixed proof original unchanged.
From explicit GAP-RAW-MARKS.json (not RNG or source physical.py imports) reconstructed S, canonical modular annihilator U, all core tangent replacement columns, pre-move J0/J1, true kernel/coker, moved quotient. Verified sole raw change owner17, coordinate0,+1; previous first17 split marks in width3, last57 width10, all appropriate nonzero anchor and core coordinate0=1.
Independent actual output:
 S shape165×74, ordered saved minor det551 mod1009, matrix SHA 5f86742a6825174d121fd21ebbf47987211ba45cc1c499a0e3f39dde093a739c.
 U shape91×165, annihilates actual S, SHA9451de43073d675bc7cb3fbfacccfdb627c58e4af788d903a6846a0b68c97f88.
 J0 273×272 rank272 saved ordered minor det459; J1 910×912 rank910 det245; K dimension2,Q dimension1; actual physical row [[385,171]].
 moved actual quotient 1183×1184, ordered saved minor det1003, matrix SHA dbcbb0992e6f5b1622881a8e94a5e994c46d305cba9366229f5161522c9d3e7f. Omitted ONLY quotient column1183; actual full raw rank13*74+1183=2145. Raw columns74*29=2146.
True prior structural child types sort (3,3,5,11;17;0,57,0,0) ambient495 raw494 true494, (3,5,10,11;57;0,0,17,0) ambient1650 raw1652 true1650. Both match previous independently audited exact DAG and this actual J. Initial rank2144. New witness fills missing one, not merely assuming physical visibility.
Characteristic-zero conclusion: raw matrix built from integer marks, common radial columns split basis⊗S span rank962, independent since S rank74. Core replacement columns projected have actual U⊗split matrix as checked. All 13 split replacements and 16 core (normalized first coord excluded) columns per actual point form affine tangent basis. Omitting sole last core quotient column1183 leaves 2145 independent RAW columns including every radial (direct sum proof via quotient); nonzero mod1009 implies char0. Therefore deleting ACTUAL LAST point index73 (whole block includes omitted column) gives explicitly independent 73*29=2117 columns, all lower via delete. Upper r74 full, all larger via add, Terracini. This is stronger explicit deletion than merely existence via 1D raw kernel.
Independent modular check implementation (read-only cwd package):
```python
import json,numpy as np,hashlib
from pathlib import Path
P=1009
z=json.loads(Path('GAP-RAW-MARKS.json').read_text())
q=json.loads(Path('GAP-MINOR.json').read_text())
d=z['dims'];core=d[:-1]; V=z['core_marks']; W=z['split_marks_after'];W0=z['split_marks_before']
assert [(i,j,W[i][j]-W0[i][j]) for i in range(74) for j in range(13) if W[i][j]!=W0[i][j]]==[(17,0,1)]
def outer(v):
    a=np.array([1],dtype=np.int64)
    for x in v:a=np.multiply.outer(a,np.asarray(x,dtype=np.int64)).reshape(-1)%P
    return a
def dg(A):return hashlib.sha256(np.asarray(A,dtype='<i8',order='C').tobytes()).hexdigest()
def det(M):
    A=np.array(M,dtype=np.int64,copy=True)%P;n=len(A);ans=1
    for k in range(n):
        poss=np.flatnonzero(A[k:,k]);assert len(poss);i=k+int(poss[0])
        if i!=k:A[[i,k]]=A[[k,i]];ans=-ans
        t=int(A[k,k]);ans=ans*t%P;f=A[k+1:,k]*pow(t,-1,P)%P
        A[k+1:,k:]=(A[k+1:,k:]-f[:,None]*A[k,k:])%P
    return ans%P
def check(M,r):
    assert list(M.shape)==r['shape'] and dg(M)==r['matrix_sha256']
    x=det(M[np.ix_(r['rows'],r['columns'])]);assert x==r['determinant_mod1009'] and x
    return x
def kernel(M):
    A=np.array(M,dtype=np.int64,copy=True)%P;nr,nc=A.shape;cols=[];row=0
    for j in range(nc):
        if row==nr:break
        k=np.flatnonzero(A[row:,j])
        if len(k)==0:continue
        i=row+int(k[0]);A[[row,i]]=A[[i,row]]
        A[row,:]=A[row,:]*pow(int(A[row,j]),-1,P)%P
        v=A[:,j].copy();v[row]=0;A=(A-v[:,None]*A[row:row+1,:])%P
        cols.append(j);row+=1
    fre=[j for j in range(nc) if j not in cols];B=np.zeros((nc,len(fre)),dtype=np.int64)
    B[fre,range(len(fre))]=1;B[cols,:]=-A[:len(cols),fre]%P
    assert not np.any(M@B%P)
    return B
S=np.stack([outer(v) for v in V],axis=1);assert check(S,q['radial'])==551
U=kernel(S.T).T;assert U.shape==(91,165) and dg(U)==q['projection_sha256']
Ts=[]
for v in V:
    tmp=[]
    for i,dim in enumerate(core):
        for j in range(1,dim):
            e=np.zeros(dim,dtype=np.int64);e[j]=1;tmp.append(outer(v[:i]+[e]+v[i+1:]))
    Ts.append(U@np.stack(tmp,axis=1)%P)
def tj(w,ps):return np.stack([np.multiply.outer(w,ps[:,j]).reshape(-1)%P for j in range(ps.shape[1])],axis=1)
J0=np.concatenate([tj(w[:3],p) for w,p in zip(W0[:17],Ts[:17])],axis=1)
J1=np.concatenate([tj(w[3:],p) for w,p in zip(W0[17:],Ts[17:])],axis=1)
assert [check(J0,q['original_J'][0]),check(J1,q['original_J'][1])]==[459,245]
K=kernel(J1);Q=kernel(J0.T).T
assert (Q[:,:91]@Ts[17]@K[:16,:]%P).tolist()==[[385,171]]
J=np.concatenate([tj(w,p) for w,p in zip(W,Ts)],axis=1)
assert check(J,q['quotient_minor'])==1003 and set(range(1184))-set(q['quotient_minor']['columns'])=={1183}
```
