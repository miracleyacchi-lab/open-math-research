# Exact marked rank in aligned ternary-frame high A/B auxiliary regime

2027-01-01 JST. Strengthens aligned skew upper to exact generic rank for a broad arbitrary C family, with actual symmetric elimination and skew-line interpolation. No reliance on GF lower or arbitrary subspace alignment.

## 1. Theorem

Vector format (3,3,C), C positive, t ordinary full affine tangents with 0<=t<=min(4,C), u A-direction auxiliary full fibers, v B-direction auxiliary full fibers, w=0 C-direction auxiliaries. Put a=u+v. If
  a >= D_sym=(6−t) C−2t,
then exact generic conormal dimension is
  (3C−2t−2a)_+,
i.e. rank 9C−(3C−2t−2a)_+.
All actual aux y/z or x/z physical marks independent variable. May be below raw expected rank. Does not claim formula when a<D_sym or w>0.

## 2. Exact ordinary conormal symmetric/skew split on generic aligned frames

For t<=4 generic ordinary projective factor lines in A3,B3 can GL-align x_i=y_i: t<=3 basis lines, t4 projective frame first3 bases fourth line sum. Nonzero representative scales irrelevant to affine tangent. Generic z_i independent by t<=C, put them to distinct first t C basis coordinates. Conormal matrix-valued H(z) splits uniquely into symmetric plus skew 3×3 parts by transpose under identification. Ordinary C-arm self-evaluations x_i^T H(z)x_i=0 constrain only symmetric. Ordinary A/B arms require H(z_i)x_i=0 and H(z_i)^T x_i=0; equivalent to separately symmetric and skew parts killing x_i. Thus true no-aux conormal DIRECT sum S_sym⊕S_skew with dimensions as follows.
Skew parts correspond vectors g(z) via 3D cross-product matrix; each ordinary slice z_i vector lies in line span x_i (dim1), free slice dim3, so dimS_skew=3C−2t.
Symmetric:
- t<=3: all slices have t prescribed diagonal entries zero, sym dimension6−t. Ordinary slice i annihilates basis vector e_i, so row and col i zero; remaining 2×2 symmetric block dim3 with t−1 other coordinate diag constraints -> dim4−t. Hence dim S_sym=(C−t)(6−t)+t(4−t)=(6−t)C−2t.
- t=4: all slices symmetric have 3 diagonal zero and fourth quadratic at (1,1,1) zero, leaving dim2 (sum three offdiag zero). For ordinary slice at one of first3 coordinates, its row/col zero leaves only one possible offdiag symmetric pair, killed by fourth quadratic. At fourth slice require symmetric offdiag matrix annihilate all-ones vector; a+b=a+c=b+c=0 ⇒ all zero in char0. Thus own four slices zero symmetric, dim S_sym=2(C−4), same formula. t0 includes no constraints, taut.
These are true exact ordinary constraints, not merely subspace counts.

## 3. Actual auxiliary self-evaluation kills all symmetric part under threshold

For A-direction aux at generic (y,z), conormal H(z)y=0, so scalar y^T H(z)y=0, involving symmetric part only. For B-direction aux with fixed x,z same scalar x^T H(z)x=0. Treat their fixed A/B factor as one generic line ℓ in identified space and C factor z free. Family of scalar tests H_sym↦ℓ^T H_sym(z) ℓ spans the whole dual of ANY subspace S_sym of symmetric-valued linear forms: a symmetric-valued linear form vanishing on every z and every quadratic self-evaluation is identically0 by polarization (char0). Thus can greedily choose dimS_sym such actual pure pairs with independent scalar tests, proving nonempty rank open for a generic auxiliary list with a>=dimS_sym. No assumption these aux pairs are independent of their own matrix constraints; scalar consequence of literal full fiber. Therefore on nonempty open every actual final conormal is skew (entire symmetric part zero). 

## 4. Exact collinearity interpolation for remaining actual skew part

Associate skew matrices with a vector g(z)∈C³ via cross product (choose fixed basis). For any nonzero fixed x, H_skew(z)x=0 iff g(z) belongs to span x (including zero). Thus ordinary constraints are g(z_i) in their t fixed distinct target lines; each aux adds same collinearity condition at its own actual z, target line its own generic A or B fixed factor. All these are two linear conditions each. 
Exact generic rank of these t+a conditions on Hom(C,C³) is min(3C,2(t+a)). To prove: ordinary first t z_i already distinct basis, target lines distinct. If t+a<=C, choose each further aux z on distinct remaining basis coordinate, each contributes two independent conditions. If t+a>=C, first fill C basis coordinates with one line restriction per column, choosing extra target lines distinct from each other and ordinary lines. Remaining variables one scalar per column along its line. Match coordinates in disjoint pairs. For each pair i,j use actual auxiliary z=e_i+e_j, with target line outside span of their two distinct lines (exists in 3D); then sum of two scalar vectors lying in that 2-plane can be in the target line only if zero, and independence forces both scalars zero. Each pair imposes exactly2. If odd last coordinate, single basis z with target line distinct kills last scalar. This gives ordered list of exact rank increments 2 except final1, and arbitrary extra marks after zero. Valid for any number of available aux by prefixes. Hence nonempty actual open with stated exact rank, no generic "random rows" shortcut. 
Both this open and §3 scalar-saturation open are in SAME actual aux pair parameter space with same fixed generic ordinary aligned frame, so intersect (irreducible product). We do not claim the special collinearity witness alone also kills symmetric. At common open, final conormal exactly skew interpolation kernel (skew satisfying all actual ordinary/aux fiber constraints); dimension formula. This proves exact generic rank for all stated counts. 

## 5. Fixed marked examples and scope

For t4,C5,a3, D_sym=2, formula corank=15−8−6=1, true rank44, for all u+v=3 (all four distributions), includes cert's exact lower44 for aux1,2. This is now standalone exact proof (no external lower needed). t4,C3 not in theorem t<=C, usual skew upper still applies but equality of ordinary z frame does not. General aligned-frame upper SHA6fb71f7003fe1575c419518bb4ea6d9e26e1abaec921c925824e46d32be0ce6b does not require t<=C, only t<=4 for alignment. No assertion ordinary C-direction aux w>0, threshold below saturation, or general min≥4. This exact marked node family should not be mistaken for AOP ordinary defect or all marked coverage. No numerical sweep, H3/Lean. Independent audit requested.

