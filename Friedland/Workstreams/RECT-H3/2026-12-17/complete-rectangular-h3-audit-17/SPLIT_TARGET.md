# Audit 17: unmarked source / split target
Official ID: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Pinned dependency: 406860f29b06ae98dba887dbedf753496ea0803d, Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/{LOWER34.md,lower34.mjs}.
Previous checkpoint: b7277ab327cc09e176bebd86871f0b13dc0bd0f9.

## General lemma (characteristic zero)
Let 2<=k<=p, n>=1, j in {0,1}, 1<=q<=p-j. F:C^p -> C^q is generic subject to F e_1=0 when j=1. For N generic pairs (x_h,y_h) in C^p x C^n and covectors beta_h, write T_iu=sum_h x_hi y_hu beta_h. Impose beta_h(F x_h)=0, T_iu=0 for i>k, and T_iu(F e_i)=0 for i<=k. Then the generic rank is
min(Nq,N+n[(p-k)(q-1)+p-1-j]).

Proof. q=1 is immediate from the radial equations. Otherwise d=q-1, B=p-k, A=p-1-j. Count equations, omit forced zero rows, and subtract the n independent relations sum_i T_iu(F e_i)=sum_h y_hu beta_h(F x_h). Independence follows from disjoint column rows and at least one nonzero active top row. This gives the rank upper bound.

Choose a pivot e_v in the top k coordinates with F e_v nonzero; choose F with every q active coordinate images independent. There are A active coordinate labels other than the pivot. Write A=dZ+ell. In each source column place B bottom-coordinate anchors, then Z products with first factor e_v+sum_{i in I} e_i for disjoint d-element label sets I, and second factor equal to that column's coordinate vector. Raw bottom equations evaluated at F e_i and the anchor radial equation yield beta(F e_i)=0 for assigned bottom labels. Top labels give this directly. Each group's radial equation now gives beta(F e_v)=0, so all basic coefficients vanish. Any subset of these base products is injective.

For N beyond n(B+Z), add M=N-n(B+Z) products with common generic x_* and generic y_h. Arrange the ell unused labels in each column by cycling among a fixed d labels; every column has distinct unused labels and their counts r_i differ by at most one. At an unused top label the private equation gives sum_h y_hu beta_h(F e_i)=0 on the extra coefficients after dividing by x_*i. At an unused bottom label the raw equation evaluated at F e_i and the anchor radial equation give the same. Choose all x_*i nonzero, Fx_* independent together with the d chosen coordinate images, and the matrix of extra second factors generic (all possible square minors nonzero). For each label the equations on M scalar coefficients have rank min(r_i,M). The radial equations permit the d scalar coordinates independently. Restriction of the full kernel to the extra coefficients is injective since the base system is injective. Thus nullity <= Md-sum_i min(r_i,M)=max(0,Md-n ell). The upper rank bound gives equality. This is a specialization witness for an open polynomial rank condition, proving the generic formula. No computation is required for the lemma.

## Application to LOWER34 section 1
Distinct source type (n,H,0), target (m,G,t), 0<=t<=m, k>=2, N=pn-H. Specialize target to independent columns with quotient dimensions q_u in [0,p-j_u], j_u=1 for the t marked columns, 0 otherwise, and sum q_u=G. In each column take p-q_u independent kernel vectors including the prescribed marked coordinate vector if present; exactly pm-G-t unmarked target products result. For each nonzero quotient apply the lemma after permuting the marked first coordinate into position 1. Additional target mark equations may be discarded. Each required rank is a nonempty open in the same irreducible product parameter space of source and split target frames. Source product independence and full raw-chart rank are generic (coordinate products give witnesses). Finite intersection gives simultaneous full rank, and the specialization certifies a nonempty open for the original unsplit target family. A zero quotient has no unknowns.

A sufficient condition is G <= (m-t)Q0+t Q1, where Qj=max{q:1<=q<=p-j, (N-n(p-k))(q-1)<=n(p-1-j)}. Heights zero through Qj are all admissible, so the total G is attainable. No necessity for unsplit targets or self pairs is asserted.

## Exact catalog classification
Deduplication of the literal pair argument tuples of pinned lower34.mjs yields:
- 677 certified distinct unmarked-source pairs, 16041 reduced columns.
- 238 other distinct unmarked-source pairs, 34885 columns.
- 1036 distinct marked-source pairs, 193542 columns.
- 392 self pairs, 60386 columns.
Total 2343 pairs, 304854 columns, matching source totals.

Reproduction (Node; pass the pinned lower34.mjs as first argument):
```js
import {readFileSync} from 'node:fs';
const data=JSON.parse(readFileSync(process.argv[2],'utf8').match(/^const data=(.*);$/m)[1]);
const seen=new Map();
function test(p,k,A,B,same){const v=[p,k,...A,...B,same];seen.set(JSON.stringify(v),v)}
function group(p,k,S){S.forEach((A,i)=>S.forEach((B,j)=>test(p,k,A,B,+(i===j))))}
for(const [a,k,n,H,l,r,u,v] of data.plain)group(a,k,[[n,H,1],[n,H,1],[l,r,0],[l,r,0],[u,v,0],[u,v,0]]);
for(const [a,k,H,l,r,u,v,S] of data.nested){const A=[k,H,k],T=[[l,r,0],[l,r,0],[u,v,0],[u,v,0]];for(const B of T){test(a,k,A,B,0);test(a,k,B,A,0)}group(a,k,T);if(S.length)group(k,k,S)}
for(const [a,...v] of data.blocks)group(a,v.length/2,Array.from({length:v.length/2},(_,i)=>[v[2*i],v[2*i+1],1]));
const counts={},cols={};
for(const v of seen.values()){
 const [p,k,n,H,s,m,G,t,same]=v,N=p*n-H-s;let label;
 if(same)label='self';else if(s!==0)label='marked source';else{
 const maxq=j=>{let q=1;while(q<p-j&&(N-n*(p-k))*q<=n*(p-1-j))q++;return q};
 label=G<=(m-t)*maxq(0)+t*maxq(1)?'unmarked certified':'unmarked not certified';
 }
 counts[label]=(counts[label]||0)+1;cols[label]=(cols[label]||0)+(k*n-H+s*(p-k-1))*G;
}
console.log(JSON.stringify({total:seen.size,counts,cols},null,2));
```

## Independent regression code and observed output
```python
import numpy as np
from itertools import product
P=1009
rng=np.random.default_rng(1701)
def rank(A):
 A=np.array(A,dtype=np.int64)%P
 r=0
 for j in range(A.shape[1]):
  v=np.flatnonzero(A[r:,j])
  if not len(v):continue
  i=r+v[0];A[[r,i]]=A[[i,r]]; A[r]=A[r]*pow(int(A[r,j]),-1,P)%P
  A[r+1:]=(A[r+1:]-A[r+1:,j,None]*A[r])%P
  r+=1
  if r==A.shape[0]:break
 return r
def check(p,k,n,q,j,N):
 F=rng.integers(P,size=(q,p));F[:,0]=0 if j else F[:,0]
 X=rng.integers(P,size=(N,p));Y=rng.integers(P,size=(N,n))
 rows=[]
 for h in range(N):
  row=np.zeros((N,q),dtype=np.int64);row[h]=F@X[h]%P;rows.append(row.ravel())
 for u in range(n):
  for i in range(p):
   z=X[:,i]*Y[:,u]%P
   if i<k:rows.append(np.outer(z,F[:,i]).ravel())
   else:
    for e in np.eye(q,dtype=np.int64):rows.append(np.outer(z,e).ravel())
 return rank(rows)
count=0;retry=0
for p,k,n,j in product(range(3,8),range(2,8),range(1,4),range(2)):
 if k>p:continue
 for q in range(1,p-j+1):
  C=n*((p-k)*(q-1)+p-1-j)
  threshold=C//(q-1) if q>1 else p*n
  for N in sorted(set(max(1,min(p*n,x)) for x in [1,n*(p-k),threshold-1,threshold,threshold+1,p*n])):
   expected=min(N*q,N+C)
   for attempt in range(5):
    got=check(p,k,n,q,j,N)
    if got==expected:break
    retry+=1
   else:raise AssertionError((p,k,n,q,j,N,expected,got))
   count+=1
print(f'PASS {count} generic finite-field systems; retries={retry}; prime={P}')
```
Observed: PASS 2757 generic finite-field systems; retries=5; prime=1009.

## Limits and next tasks
The regression systems are NOT the earlier 2757 outstanding original certificates. Overlap of the 677 analytically certified pairs with earlier replay is unknown, so no cumulative addition. Remaining 1666 pair classes, other certificate types and global geometry still require independent audit or their existing certificates. No H2 changes, no Lean changes, no official submission. Novelty not established.