# Independent mathematical and fixed-raw physical audit: weighted all-type two-axis private flow

2027-01-01 UTC. Source:
- /tmp/aop-weighted-two-axis-private-flow-lpEzOX/PROOF.md SHA256 df423d040d093f9a4f63648692af4c69ee39887999a067e2558bffcfc4eeb1fa (direct readback)
- original ZIP SHA256 f05b1d44de3521f9225fc7226da7db303bfda0620d455438724d7c4892b380c8
- original prior gate PROOF SHA256 fc18e414748925bf618946bdab5370d93311214b5e6ef22604ffb14b2d331b4c
- all listed SHA256SUMS entries verified actual rc0, no source changes.
Verdict mathematical PASS under exact stated raw source/augmented recipient and indivisible routing gates. Independent fixed raw GF1009 control replay PASS. This is genuine physical first-order rank lower, not universal exact marked leaf, no Lean/AOP whole-domain claim.

## Actual source and receiver rank conditions

At coordinate D/E grid, own base marked tuple raw independent is explicit required condition. Incoming pure labels in a cell distinct from its own owner tuple and from other incoming labels, even though reused in other cells. True local rank=min(P,raw) from generic pure-span rank (condition on own actual tuple, add independent pure labels avoiding proper span). Every cell nonempty rank-open on same actual underlying owner product; no independent duplicate copies used.

Selected source block X is one incoming actual pure label, type A whole true base-factor fiber, type O actual reduced G core tangent chart columns of one own ordinary label. Delete selected entire blocks. For selected O keep its existing ONE own pure radial and remove only other G genuine chart columns, treating that remaining actual core mark as a pure label (now not among own ordinary tuple). Original own raw independence implies the remaining own owner tuple independent by deleting whole marked owner families; selected O radials are now disjoint freely variable mark labels alongside unchanged incoming labels, so pure padding gives rank=min(P,w_g−s_g). Weight gate s_g≤source k_g=w_g−P means full. The undeleted full row span yields true surjective projection of ker J_g onto ALL selected literal coordinates, no arbitrary coefficient matrix assumption. For recipient, selected X and A owners are absent in its original data (correct support and fixed D index). Selected O owner has precisely one actual incoming radial already present at recipient D neighbor, and promotion adds only G reduced core columns, not duplicated radial. Augmented recipient actual base marked tuple raw-independent is separate mandatory proof; all unchanged pure labels disjoint, so rank=w_h+t_h when t_h≤actual gap. Thus actual derivative block images independent in recipient quotient jointly. This validates both rank-map assertions on actual source/recipient common parameter product.

## Genuine physical support and simultaneous rank

D fixed-axis movement of each X external ordinary (own E different) contributes exactly its true E-replacement pure column in this E fiber, and true Eaux contributes exactly one actual pure column there. A base aux all its b literal columns in one cell move together with same physical D rate. O full ordinary uses base tangent chart columns including radial once; moving actual D vector changes all G reduced base columns into recipient same physical variations, and its radial derivative into already present recipient D-neighbor incoming radial is zero in quotient. D replacements are fixed basis vectors complementary to moving D mark, independent of actual original D vector and derivative0. E replacements only in other E fibers. Hence a selected owner at most once per one E-fiber yields no extraneous same-fiber source blocks besides the routed weight (radial already killed). Movement rates tied across entire owner block, not independent per raw column. A single fiber can set other all rates0, use actual source coefficient surjection, block scalar nonzero rates, and recipient joint injectivity to attain sum of selected weights. The global first derivative remains block diagonal by E coordinate. Each fiber lower-rank condition nonempty open in SAME actual owner/control product; intersect, allowing repeated global owners in different fibers without claiming incompatible explicit rate assignments simultaneously. Then true projection QJ'(0)K rank gain by Schur complement first-order minor as established. Valid for literal routing and all actual local rank proofs. No statement unsupported when those fail.

## Fixed example and old-gate failure

Core(3,3,4), D=2,E=3, three ordinary, three A3 base auxiliaries, Daux78, Eaux6 (no other types); nominal raw3*11+3*3+2*78+3*6=216. Each fiber source cell D0 has ordinary base tangent8, A3 fiber3, Daux26, E ordinary2=39; target D1 has D-neighbor radial1, Daux26, Eaux6=33. Source true base raw11 and target promoted base fiber3 valid; independent actual minors below verify all true central/deleted/promoted ranks (so CP0950 unnecessary for THIS finite point lower). Source deletion leaves36 raw full; target augmentation brings36 raw full. One weight3 base aux movement per fiber gives central207 + control9 =216 full. General weighted theorem requires actual certificates for arbitrary base tuples.

Original S gate obstruction matched prior source formula: d=2,P=36,G=7, global t=3,u_E=6. Perfect sign all fibers room=0 means 8C_j+3A_j+2U_j=63. Each A_j odd and total3 -> each1; U_j=30−4C_j. Since total C_j=3, some C odd=1 or3; S lhs=C+7ceil(C/2)+3+U=37 or38 respectively exceeds36. Thus outside previous designated-axis sign-and-S roster gate, no claim all other earlier methods fail.

## Independent literal GF1009 reconstruction

Read saved ACTUAL.json physical core factor vectors; do not run author's verify.py (would rewrite source). Independent exact RREF/kernel and literal factor replacement columns reconstruct source 36×39, target 36×33, deleted source/augmented target rank36, and restricted control 3×3 in each fiber. Canonical free-variable RREF basis matches stored controls exactly, determinants computed independently by explicit 3×3 formula.

```python
#!/usr/bin/env python3
# Independent reconstruction from saved ACTUAL.json. No modifying source, no author rank function.
import json
from itertools import product
from math import prod
from hashlib import sha256
from pathlib import Path
root=Path('/tmp/aop-weighted-two-axis-private-flow-lpEzOX')
p=1009
a=json.loads((root/'ACTUAL.json').read_text())
def tr(M):return list(map(list,zip(*M)))
def puro(m):
 return [prod(x)%p for x in product(*m)]
def repl(m,axis,k):
 q=[v[:] for v in m];q[axis]=[int(j==k)for j in range(len(q[axis]))]
 return puro(q)
def ordcols(m):return [puro(m)]+[repl(m,j,k)for j,d in enumerate((3,3,4))for k in range(1,d)]
def rref(A0):
 A=[[(x%p)for x in row]for row in A0]
 pivot=[];r=0
 for j in range(len(A[0])):
  ix=next((i for i in range(r,len(A))if A[i][j]),None)
  if ix is None:continue
  A[r],A[ix]=A[ix],A[r]
  v=pow(A[r][j],-1,p)
  A[r]=[v*x%p for x in A[r]]
  for i,row in enumerate(A):
   if i!=r:
    v=row[j]
    if v:A[i]=[(x-v*y)%p for x,y in zip(row,A[r])]
  pivot.append(j);r+=1
  if r==len(A):break
 return A,pivot
def rank(A):return len(rref(A)[1])
def kernel(A):
 R,P=rref(A);Pset=set(P);N=len(A[0]);free=[j for j in range(N)if j not in Pset]
 basis=[]
 for f in free:
  v=[0]*N;v[f]=1
  for i,c in enumerate(P):v[c]=-R[i][f]%p
  basis.append(v)
 return tr(basis)
def dot(A,B):return [[sum(x*y for x,y in zip(row,col))%p for col in tr(B)]for row in A]
def det3(M):
 a,b,c=M[0];d,e,f=M[1];g,h,i=M[2]
 return (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))%p
for j in range(3):
 O=a['ordinary'];D=a['Daux'];E=a['Eaux'];AA=a['Aaux']
 F=[repl(AA[j],0,k)for k in range(3)]
 Xkeep=ordcols(O[j])+[puro(z)for z in D[j]]+[puro(O[h])for h in range(3)if h!=j]
 X=tr(Xkeep+F)
 Ycols=[puro(O[j])]+[puro(z)for z in D[j]]+[puro(z)for z in E]
 Y=tr(Ycols)
 K=kernel(X);Q=tr(kernel(tr(Y)))
 assert rank(X)==36 and rank(Y)==33 and len(K[0])==3 and len(Q)==3
 assert all(not any(row)for row in dot(X,K))
 assert all(not any(row)for row in dot(Q,Y))
 assert rank(tr(Xkeep))==36 and rank(tr(Ycols+F))==36
 Phi=dot(dot(Q,tr(F)),K[-3:])
 assert Phi==a['controls'][j]['Phi'] and det3(Phi)==a['controls'][j]['det']
 print('fiber',j,'Phi',Phi,'det',det3(Phi),'true ranks central36/33 deleted/promoted36/36')
 assert det3(Phi)
print('central rank',3*(36+33),'control gain',9,'final',216)
print('PASS independent actual controls')
```

Actual Python stdin rc=0:
```text
fiber 0 Phi [[728, 329, 499], [295, 276, 971], [123, 510, 260]] det 812 true ranks central36/33 deleted/promoted36/36
fiber 1 Phi [[440, 383, 189], [321, 260, 141], [650, 348, 210]] det 883 true ranks central36/33 deleted/promoted36/36
fiber 2 Phi [[30, 427, 995], [480, 419, 79], [572, 11, 742]] det 437 true ranks central36/33 deleted/promoted36/36
central rank 207 control gain 9 final 216
PASS independent actual controls
```

Since all fixed ranks reach their applicable raw/ambient upper, nonzero modular pivots lift to characteristic-zero exact local ranks, and nonzero physical restricted control minors lift as in true Schur argument. No enormous parent tangent matrix required; no random search. Audited theorem valid conditional actual lower, exact when required kernel/gap reached. 
