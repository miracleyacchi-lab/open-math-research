# Independent audit: CP0857 overcomplete d+h owner marked leaf with disjoint pair support

Audit of the Dreamer handoff 2027-01-01 07:06 UTC, source checkpoint CP0857 f8d726d3030e602e1665573b4377084e6996ab13, extension note /agent_notes/dreamer_runs/heartbeat/2027-01-01/07-06-03Z.md. Verdict: mathematical PASS for exact sufficient gate stated below. This is a paper-level actual physical marked rank theorem, not Lean acceptance, not all-AOP, and the failure of its gate is inconclusive.

## Exact statement

Over an infinite field (in particular characteristic zero), let X be the Segre tensor product with distinguished factor A of vector dimension d and complementary tensor product W=⊗_j W_j of dimension M, with at least three factors W_j of dimension at least two (trivial one-dimensional factors may be ignored). Consider t full tangent owners, u pure A-auxiliary full fibers, and v other-axis auxiliary full-fiber owners. All labels genuinely independent except the arms of any one actual owner. For each full tangent owner let its W-side subspace U_l be the actual affine tangent in W, counting weight w_l=dim U_l−1=Σ_j(dim W_j−1). For a non-A auxiliary owner on one W axis, let U_l be the true full W-axis fiber, w_l=dim U_l=dimension of that axis. The label set of t+v owners with a distinguished A mark has t+v=d+h, h≥0, and q=t+u≤M.

Choose d baseline owners and h additional owners; assign each additional owner a distinct unordered pair {i,j} of baseline owners so all h pairs have mutually disjoint two-element supports. (Hence 2h≤d.) Suppose q+w_i+w_j≤M for every such pair, computed using the BASELINE owner weights. No bound involving the additional owner's weight is needed. Then generic true marked affine rank is exactly
    d q + Σ_{all t+v distinguished owners l} min(w_l,M−q).
At h=0 this is CP0857's independent distinguished-vector gate. For h>0 the result allows several excess distinguished labels without assuming independent extra quotient images. It neither proves generic expected rank in all marked profiles nor implies failure means a geometric defect.

## Independent mathematical verification

Let S be the span of the t actual ordinary pure W core points and u actual A-auxiliary pure W core points. Generically dim S=q: independent pure points span W, so each successive point can avoid the preceding proper linear span (or use a pure coordinate basis witness for q≤M). The actual ordinary tangent at a⊗p is A⊗p + a⊗T_p W. The A auxiliary is A⊗p, non-A auxiliary is a⊗U. Thus, after quotient by actual common A⊗S, the remaining columns are exactly the subspaces a_l⊗V_l in A⊗(W/S), with V_l=(S+U_l)/S. No nominal auxiliary radial is inserted into S. For ordinary label l, U_l contains its own pure p_l. The other q−1 points defining S are independent free pure-point parameters; conditioned on U_l, a basis of their images in W/U_l can be selected as needed because pure tensors span W. So generically dim V_l=min(dim U_l−1,M−q)=min(w_l,M−q). For an auxiliary l not on A, U_l is independent of ALL q common pure labels, similarly dim V_l=min(w_l,M−q). This gives both the required individual equalities on nonempty rank-open sets (given dim S=q) and the generic upper rank by summing all those dimensions over the common A⊗S.

For a prescribed pair i,j of distinct labels, first show true generic U_i∩U_j=0. Coordinate witness, with all nontrivial W factor coordinates of label i equal to index 0, and all corresponding ones of label j equal to index 1. This uses real actual physical pure-factor vectors, possible simultaneously for those two labels, not arbitrary Grassmannians. Their full tangents have coordinate support with at most one changed factor from each respective center; centers differ in at least three factors, so such supports disjoint. For full tangent versus auxiliary fiber, the latter fixes all but one W factors and hence forces at least two nontrivial coordinates to index 1 when the tangent center is all index 0; supports disjoint. Two auxiliary fibers either vary the same axis (fixing at least two other nontrivial factors) or different axes (fixing at least one shared nontrivial factor), with a conflicting fixed coordinate, again disjoint. Auxiliary directions of dimension one only improve disjointness. Thus rank max of concatenated genuine U_i,U_j realized, hence this disjointness holds on a nonempty open. This use of ≥3 nontrivial core factors is necessary to this coordinate argument; no such inference is made for two-factor core.

Write p=number of ordinary labels among i,j (p=0,1,2). Their own p pure radials are already in U_i+U_j; by U_i∩U_j=0 they are independent when both present. Then dim(U_i+U_j)=w_i+w_j+p. At the fixed independent coordinate two-label witness, the remaining q−p ordinary/A-aux pure labels are unconstrained independent parameters. Because their pure tensors span W, one can successively choose q−p whose images modulo U_i+U_j are independent, since q+w_i+w_j≤M is EXACTLY q−p≤M−(w_i+w_j+p). It follows on a nonempty minor open that dim(S∩(U_i+U_j))=p, not a generic-position claim about arbitrary subspaces. As separately dim(S∩U_i)=1 for ordinary and 0 otherwise under the same pair inequality, dim(V_i+V_j)=w_i+w_j, each dim V_i=w_i or V_j=w_j, and hence V_i∩V_j=0. This remains a nonempty open jointly with dim S=q and all individual rank conditions, by irreducibility of the parameter product of true W owner factor vectors and A-aux core vectors. Impose this finite collection for every designated pair, including the conditions on all additional owners. These proof witnesses need not be the same initial specialization; the nonempty opens intersect in the same irreducible actual core-label space.

Now specialize the A vectors of the d baseline owners to distinct basis vectors e_1,…,e_d. There is no restriction on their W vectors from this specialization. Their quotient spaces lie in distinct coordinates and have independent sum. Modding out by this baseline sum leaves direct sum of d actual slice quotients (W/S)/V_i. Set the genuine A vector of an additional owner l with assigned pair {i,j} to e_i+e_j. Its induced map from V_l into the two slice quotients is
    z ↦ (z mod V_i, z mod V_j).
Kernel is V_l∩V_i∩V_j=0 by the previous actual projected pair disjointness, so its rank is exactly dim V_l (even if w_l is larger than each separate slice quotient; no unrestricted matrix substitute). Distinct extra supports use disjoint slice pairs, hence their images in this quotient have independent sum. The resulting actual specialized affine marked rank is exactly the displayed upper bound. Nonzero minor at this actual A specialization and common W tuple proves generic lower rank in unrestricted physical parameter space. Therefore the exact formula follows. If generic expected count is larger than this sum, the formula gives the smaller actual rank; no assumption of expected count is required.

No missing raw-motion interaction: this is direct genuine tangent/auxiliary placement, not a claim of generic arbitrary block matrices or a first-order deformation. Neither baseline pair nor extra contributor uses fictitious radial labels. For the example q+w_i+w_j=10 and 11≤12, so no truncation on baseline. All 6 distinguished owners, 7 labels total with A auxiliary, contribute actual. 

## Independent GF1009 reconstruction

Exact replay below uses only the prescribed physical factor LCG marks and actual tangent columns, with duplicate radial columns intentionally kept. The 48×44 rank is 35, expected affine marked count 3·8+(4+2+2+3)=35. q=4, A dim4, M=2·2·3=12, baseline weights (4,4,2,3), additional weights (4,2), pairs (0,2),(1,3). Sum 4q+4+4+2+3+4+2=35. Since all full/aux columns are integer lifts of these genuine modular marks, the nonzero 35×35 minor modulo 1009 also gives a characteristic-zero lower witness; this independent finite replay is a sanity check of physical realization, not the universal proof.

```python
#!/usr/bin/env python3
# Actual physical GF1009 witness for overcomplete CP0857 disjoint two-slice pair gate.
from itertools import product
from hashlib import sha256
p=1009
dims=(4,2,2,3)
axes=list(product(*[range(d) for d in dims]))
z=42
def basis(d,i):
 return [int(j==i) for j in range(d)]
def nextvec(d):
 global z
 v=[1]
 for _ in range(d-1):
  z=(1664525*z+1013904223)%(2**32)
  v.append(1+(z%1008))
 return v
def add(x,y): return [a+b for a,b in zip(x,y)]
# kind -1 full tangent; otherwise auxiliary direction.
spec=[(-1,basis(4,0)),(-1,basis(4,1)),(1,basis(4,2)),(3,basis(4,3)),
      (-1,add(basis(4,0),basis(4,2))),(2,add(basis(4,1),basis(4,3))),
      (0,basis(4,0))]
marks=[]
cols=[]
for owner,(kind,x) in enumerate(spec):
 v=[x]+[nextvec(d) for d in dims[1:]]
 marks.append(v)
 dirs=range(4) if kind<0 else [kind]
 for i in dirs:
  for k in range(dims[i]):
   vv=v[:]
   vv[i]=basis(dims[i],k)
   col=[]
   for a in axes:
    c=1
    for j,l in enumerate(a): c=c*vv[j][l]%p
    col.append(c)
   cols.append(col)
mat=[list(row) for row in zip(*cols)]
assert len(mat)==48 and len(cols)==44
digest=sha256(('\n'.join(' '.join(map(str,row)) for row in mat)+'\n').encode()).hexdigest()
M=[row[:] for row in mat]
rank=0
pivots=[]
for j in range(len(cols)):
 i=next((i for i in range(rank,len(M)) if M[i][j]%p),None)
 if i is None: continue
 M[rank],M[i]=M[i],M[rank]
 piv=M[rank][j]%p
 inv=pow(piv,-1,p)
 M[rank]=[a*inv%p for a in M[rank]]
 for k in range(rank+1,len(M)):
  b=M[k][j]
  if b: M[k]=[(a-b*c)%p for a,c in zip(M[k],M[rank])]
 pivots.append(j)
 rank+=1
print("physical marks:")
for (kind,_),v in zip(spec,marks): print(kind,v)
print("shape",len(mat),len(cols),"sha256",digest)
print("rank",rank,"pivot_columns_zero_based",pivots)
assert rank==35
assert 4*4+3*4+2+2+3==35
print("PASS")
```

Actual Python 3 stdin replay, exact exit status 0:
```text
physical marks:
-1 [[1, 0, 0, 0], [1, 578], [1, 269], [1, 60, 79]]
-1 [[0, 1, 0, 0], [1, 118], [1, 833], [1, 1008, 899]]
1 [[0, 0, 1, 0], [1, 570], [1, 549], [1, 644, 711]]
3 [[0, 0, 0, 1], [1, 158], [1, 665], [1, 296, 555]]
-1 [[1, 0, 1, 0], [1, 162], [1, 381], [1, 44, 719]]
2 [[0, 1, 0, 1], [1, 246], [1, 417], [1, 336, 515]]
0 [[1, 0, 0, 0], [1, 474], [1, 309], [1, 756, 551]]
shape 48 44 sha256 1ec7b735792b791859012c6632156c9d44baf3043c0cf74a1799340ac9c18b1c
rank 35 pivot_columns_zero_based [0, 1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 14, 15, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35, 36, 38, 39, 40, 41, 42, 43]
PASS
```

## Scope and dispatcher consumption

For a marked recursive node and any chosen axis with ≥3 other nontrivial factors, compute h=t+v−d. When 0≤h, 2h≤d, q=t+u≤M, choose d actual baseline owners and seek a matching of h disjoint pairs with weight sums ≤M−q; if it exists, this exact formula can bypass both recursive child rank guesses and mixed transfer. For example the greatest excess can occur when all weights are equal and q+2w≤M. Gate failure alone yields no rank or defect conclusion. The earlier t+v≤d CP0857 regime is unchanged. This audit has no Lean verification and no claim of new literature novelty; it certifies the supplied extension and exact GF witness.
