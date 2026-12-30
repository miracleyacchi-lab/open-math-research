# One-hole integer-density seam: broader signed arithmetic window, including all equal macro slopes at C≥3

This supersedes the narrower integer-square allocation gate in AOP-TwoMacro-IntegerDensity-OneHole-IntegerBalance-AllRanks. It uses the independently checked/awaiting final audit actual high-high maximal-rank submatrix theorem (AOP-TwoMacro-IntegerDensity-OneHole-HighHighRestriction-ActualRank) rather than requiring exact equal integer counts per high group. Low-low rank uses the actual slot-packing source. No claim of arbitrary P,Q,C absent the following literal arithmetic gates.

## 1. Exact theorem
Fixed actual core with M ambient dimension, C=dim(projective core)−1≥3. Integers P,Q≥C+1, P+Q=M. Let A=P−1, B=Q−1, L=ceil(CPQ/M), D=CPQ−(L−1)M. Assume D≥C. For EACH λ∈{L,L−1}, put
 D_λ=CPQ−λM,
 X_λ=(λ−1)(A+B)−C A B.
Require λ≥max(P,Q) (so initial dummy baselines exist) and integers
 0≤h_R≤min(C−1,λ−Q),   0≤h_C≤min(C−1,λ−P),
with N_h=h_R A+h_C B satisfying the corresponding signed window:
  λ=L:     X_λ+D_λ−C ≤ N_h ≤ X_λ,
  λ=L−1:   X_λ ≤ N_h ≤ X_λ+D_λ−C.
Then for every integer t≥L, the genuine format (fixed core,Qt,Pt) has all secant dimensions expected. Arithmetic is a bounded finite sum-of-two-integers test in the fixed core parameters, not a finite rank witness sweep. Upper/lower may choose different h values. Both critical rank integers are PQt−L and PQt−(L−1) by exact §1 of the earlier square-balance proof, since L0−g(t)<C/M≤D/M.

## 2. Proof of extension over earlier square grouping
Use identical packet graph: λ separate K_{Q,P} each missing one edge, remaining t−λ complete packets. Complete packets actual maximal transfer by universal complete-packet theorem; external low pools physically disjoint (no occupied LL). Every one-hole packet has the exact initial dummy-radial baseline, consuming2AB high-high source and target rank, leaving actual high-high relation K′ dimension C′=C−2 per high cell and all mixed source relations. Its remaining high-target row count is
 T0 = (λ−Q) A+(λ−P) B.
Assign h_R entire remaining row-target external groups to mixed low row, h_C entire remaining col-target groups to mixed low column, using the actual groupwise mixed test proof. Set ordinary high-high moves into these groups zero, and mixed moves into other groups zero. These mixed-target groups are onto by actual test maps, row/column source residual dimensions C−1−h_R and C−1−h_C, respectively. The remaining high targets for high-high K′ are exactly
 l_H=λ−Q−h_R row groups, m_H=λ−P−h_C col groups.
Both nonnegative. Their count T′=T0−N_h, high-high source count C′AB, and
 T′−C′AB=X_λ−N_h.
The actual arbitrary-count high-high rank theorem of the one-hole restriction source gives min(T′,C′AB), with no requirement of square/integer occupancy. In lower sign the window ensures T′≥C′AB: all high-high sources consumed; possibly unfilled high-target cokers are allowed for full COLUMN rank, and mixed-target groups disjoint. Upper sign T′≤C′AB: all high-target rows consumed; surplus high-high source kernel can be IGNORED when proving remaining LL row rank. Mixed residual subspace (direct product by cells) lies in actual high-target kernel; all dummy own motions exact zero on high-high K′, and on mixed sources only LL blocks as previously proved. The initial baseline rank stays full on a generic open in the dummy variables and has fixed kernel K′⊕mixed, despite changing sparse dummy choices.

Total mixed residual capacity per low row A_cap=(C−1−h_R)A, per low col B_cap=(C−1−h_C)B. Arithmetic
 A_cap+B_cap−2λ
   = (C−1)(A+B)−N_h−2λ
   = X_λ+D_λ−C−N_h .
Thus lower window gives A_cap+B_cap≤2λ, and upper gives A_cap+B_cap≥2λ. The cyclic slot allocation of the square-balance proof works verbatim with these capacities: lower all mixed source slots allocated, upper truncate utilized capacities to sum2λ; full cyclic difference offsets for row and col capacities floor(half), extra singleton offset shared if both odd, within each row/col exclusive pairs and paired odd leftovers. Every source receives ≤its capacity and at most one singleton; actual LL slot packing lemma establishes maximal allocated rank. The high-high ordinary motion may induce a fixed LL map on mixed residual, but adding actual LL own-motion space preserves leading nonzero minor of its maximal rank witness, as previous §5; other high-target rank unchanged. Lower full column rank on high-high plus mixed residual, ignoring spare high target and LL coker; upper full row rank on all high target+LL, ignoring surplus high-high source. Common actual rank opens across packets combine. Schur derivative yields expected dimensions at criticals, hence every rank. No square group balance was used.

## 3. Unconditional new subfamily: equal macro slopes P=Q=n
Let n≥C+1,C≥3 and M=2n. Then the theorem applies for EVERY such actual fixed core, any C parity, all integer t≥L=ceil(Cn/2). (Core ambient equality M=2n, not arbitrary equal macro dimensions independent of core. Actual format has two equal macro vector axes nt,nt.)

Here A=B=n−1,
 X_λ=A(2(λ−1)−C A).
If Cn is even, L=Cn/2, D=2n≥C.
- Lower λ=L: X_λ=A(C−2). Choose h_R+h_C=C−2, possible since λ−n=(C−2)n/2≥C−2 and each h bound C−1. N_h=X_λ, satisfying window (D_L=0).
- Upper λ=L−1: X_λ=A(C−4). For C≥4 choose h sum C−4, possible since λ−n=(C−2)n/2−1≥C−4. Then N_h=X_λ fits. For C=3, X_λ=−A, choose h_R=h_C=0; upper endpoint X_λ+D−C=−(n−1)+2n−3=n−2≥0. λ−n=n/2−1≥0 because n≥4 and here n even.
If Cn is odd, both C,n odd and n≥C+2≥5. L=(Cn+1)/2, D=n≥C.
- Lower X_λ=A(C−1), choose h sum C−1; λ−n=((C−2)n+1)/2≥C−1.
- Upper X_λ=A(C−3), choose h sum C−3; λ−n=((C−2)n−1)/2≥C−3.
N_h=X_λ in both (lower D_L=−n). All choices respect λ≥n and the bounds; e.g. the entire indicated h sum may be assigned to one side, since it is ≤C−1 and ≤both available group counts.

Thus equal normalized density seam with arbitrary real physical fixed core dimension product even, C≥3 and n=M/2≥C+1, is completely covered without the former even-C restriction. Unequal P,Q frequently satisfy the signed windows as well, but not universally asserted. If D<C then upper per-hole capacity is intrinsically negative; this proof needs a genuine cross-packet repair, not merely different h. If no integer h hits the respective windows, a more refined mixed high-target allocation is still required.
