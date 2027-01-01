# Upper ordinary critical rank with arbitrarily large even minimum: (2k,B,B+2k−1)

Paper-level extension of the actual ordinary paired transfer proof for (4,B,B+3) (source SHA256 33019885e3b05289ea96df7b383db0d0e7a0bc002a3245ec3495e64fcf8f852a, receiver 3-free-column witness and genuine ordinary pole relations). Uses CP0886 actual high row exact local marked ranks (source SHA256 12cbd4bf3f3389eb0f208bc113b4029f0ea3a9243334bbbcd5661f1c7ea5fd8c). It closes the upper adjacent ORDINARY rank, hence all larger ranks, for arbitrary even minimum dimensions under stated B threshold. The lower adjacent rank is NOT proved here except k=2 by prior family. No whole AOP/Lean claim, no novelty assertion relative to existing literature.

## 1. Exact upper statement and arithmetic

Let k≥2, B integer≥2k and sufficiently large, e.g. B>k(4k−3). Put A=2k, C=B+2k−1. Original tensor format (A,B,C) with only ordinary full tangent owners. Let D=A+B+C−2=2B+4k−3. The exact critical upper ordinary rank is
    r_+=ceil(A B C / D)=kB+h,
    h=ceil(kB/(2B+4k−3))=ceil(k/2)
for this B threshold. Indeed A B C =kB·D+kB, and 0<kB/D<k/2. If k even 2q, B threshold implies kB/D>q−1; if k odd 2q+1, implies >q. This gives asserted h, positive and h≥k−h. Also B>2h. We prove actual generic span of r_+ true ordinary tangents is full A B C. Then all r≥r_+ full by extending witness, no lower rank implication.

Split A as direct sum of k genuine binary slabs A_1,…,A_k (each vector dimension2). Put B+1 ordinary owners in each of h donor slabs, B ordinary in each of k−h receiver slabs. Total true ordinary count h(B+1)+(k−h)B=kB+h. Every ordinary pure core p=y⊗z supplies its genuine full A radial, so for any other slab it appears as one A_i-direction pure auxiliary. No globally added auxiliary point.

Each donor local actual marked profile in (2,B,C) has t=B+1 ordinary and u=r_+−t=(k−1)B+h−1 A-aux, no B/C aux. CP0886 strict high row rcell=B−1,q=C−t=2k−2,hcell=2 gives rcell q≤2u, hence actual full rank 2BC. Each receiver local profile t=B, u=(k−1)B+h, equality high row rcell=B,q=2k−1,hcell=2, has exact corank
    gamma=B(2k−1)−2((k−1)B+h)=B−2h>0.
Its actual rank equals 2BC−gamma. These local rank conditions are nonempty actual joint opens: in each local slab its own ordinary physical labels and its opposite-slab pure radial labels are truly free independent core data. All local rank opens intersect in the same irreducible product of true owner core vectors and slab split vectors. We will fill each receiver actual gamma via a dedicated donor.

Because h≥k−h, choose an injective assignment of one distinct donor slab to each receiver slab. Other donors remain entirely unmoved. For each assigned donor choose disjoint pair pattern on its B+1 true ordinary labels as (4,B,B+3) §4–5 (depends only on B parity and B mod6), and controls in its ASSIGNED receiver slab, one member per pair. No movement into any other slab.

## 2. Actual receiver coordinate probe witness with c extra free columns removed

Fix one assigned receiver slab and its donor. We need a nonempty rank-open on shared physical core data and this pair's control variables where the reciprocal actual crossed probes of those fixed donor pairs span the receiver Q. We use receiver coordinate model already proven in CP0886: receiver B own ordinary labels y'_j=e_j coordinate B basis, z'_j distinct first B C basis vectors, x'_j distinct split lines in its own binary slab. Conormal after these actual own ordinary labels is exactly B scalar forms on the q=2k−1 free C coordinates, each B row with a fixed nonzero dual line ell_j in A_R^*, lines pairwise independent. Ordinary own A radial and other columns kill all occupied C coordinates; actual row constraints leave one line per row.

Divide free coordinates into three designated coordinates plus extra subspace of dimension c_extra=2k−4. Other opposite-slab ordinary labels EXCLUDING the assigned donor's B+1 amount
    r_+−B−(B+1)=(k−2)B+h−1≥(k−2)B.
Each genuinely contributes one A_R radial at its own pure core. Specialize (k−2)B of those available OTHER ordinary core labels to kill exactly B(2k−4) scalar variables on the extra coordinates:
- cyclic list of B row indices repeated c_extra times, partition into blocks of size2 (total even, each block distinct indices because B≥2);
- one genuine pure core mark per block with B-space vector sum of two selected coordinate basis rows, and C-space Vandermonde vector (1,λ,…,λ^{c_extra−1}) on extra free coordinates only, λ distinct;
- the actual A_R radial evaluates sum of these two distinct ell lines times their scalar forms; their independence gives precisely two independent scalar evaluations on those rows. Each row occurs c_extra times with distinct λ, eliminating its whole extra-coordinate form. True core marks are products y⊗z with y actual B vector; no separate fake per-cell owner.
Number of marks B c_extra/2=(k−2)B. If k=2 no extra columns/marks needed. This packing works for every B parity because c_extra even. Remaining h−1 other ordinary pure radials may be arbitrary; once augmented span full they cannot hurt. No extra global ordinary labels beyond original r introduced.

Now on the remaining three free coordinates, apply exact receiver witness from ordinary (4,B,B+3) §3–5 using the assigned donor's B+1 genuine ordinary core labels and fixed disjoint pairs. That proof for every B≥4 constructs actual core products y,z and actual pair directions whose shared A_R radial constraints plus BOTH reciprocal probes [a_pair⊗y_i⊗z_l], [a_pair⊗y_l⊗z_i] kill all 3B scalar cells. It depends only on these three coordinates, so embed its z choices into these designated last free coordinates. Other slab radial choices above killed every extra column before this step. Therefore the true receiver span plus actual paired cross vectors is full 2BC in this physical coordinate witness. Some opposite ordinary cores may coincide at this witness; full augmented rank minor only, no claim of their generic local ranks there.

This proves nonempty rank-open of the augmented receiver rank on the SAME global pure ordinary label parameter product (all slab cores actual vector factors y,z) and pair controls. For different assigned receiver slabs, the above individually specialized witness can prescribe other slabs' core data differently; no simultaneous adherence to their coordinate witnesses needed. Each is a nonempty open in the same irreducible product of all physical core labels and control vectors (each assigned donor controls free in its unique target slab), so all receiver augmented-full conditions intersect with every true local rank condition and every donor B+1 y-frame open (any B of its actual donor y vectors independent). This is crucial; no assumption labels common to receiver and donor independent of S. All shared radials are exactly their original ordinary pure cores.

For transparency, ordinary B+3 three-column probe lemma used here: group paired receiver rows, colors 0,1,2 missing; each group gets two donor pure labels y sum of its two rows and z the other two colors; reciprocal disjoint pairing across missing colors gives two independent cross restrictions per completed group. Balance color group counts and use extra donor labels as in six parity/remainder cases of the cited proof (for singleton odd B, two additional labels attached to unmatched/broken reciprocal edges). It explicitly kills all three-column scalar cells for every B≥4 by actual cross vectors and true shared A_R radial marks. In present witness no extra variable direction interferes because prior genuine A radial constraints already zero those columns.

## 3. Actual rational ordinary movements simultaneously over all paired slabs

For each assigned donor binary slab its B+1 generic actual ordinary y frames satisfy unique dependence Σ c_i y_i=0 with every c_i≠0. On its split chart x_i=(1,ξ_i) with distinct ξ, source l true radial relation is
    e⊗y_l = x_l⊗β_l + Σ_{i≠l} λ_il x_i⊗y_i,
    λ_il=−c_i/[c_l(ξ_i−ξ_l)], β_l=−Σ_{i≠l} λ_il y_i, e=(0,1).
Tensor with actual z_l; these are respectively genuine full A radial of chosen ordinary, its actual B tangent, and other physical C arms. Shared full A⊗S of ALL ordinary core points fixed. Thus after mod S relation lies in donor kernel. Physical movement x_i→x_i+a_i into assigned receiver, leave unmatched zero, gives exact receiving output
    Σ_{i≠l} λ_il (a_i−a_l)⊗y_i⊗z_l
mod that receiver. The own B-arm correction included even when l moved.

Assign distinct split centers per donor's disjoint label pairs/unmatched, approach ξ_i→ξ_l only within pair via parameter ε. Scaling paired source relation by partner difference gives limit reciprocal crossed vector scalar nonzero. At permitted ε≠0 actual ξ distinct, true relation. If crossed probes span recipient Q (as proven on generic common core/control open above), limiting receiving minor nonzero, hence actual physical transfer into that Q on nonempty open of distinct donor split data. No claim donor full on singular coincidences. Intersect with true donor full/open; do this for all assigned donors on SAME joint variable space. Each donor's split vectors independent of others and receiver core geometry, so all nonempty relation rank opens intersect with core/control/true local rank chart. No need choose a singular degeneration simultaneously with coordinate witnesses. One genuine common tuple and one actual movement per paired source label suffices.

Now quotient whole parent by the fixed genuine A⊗S where S is span all original ordinary pure cores. Every moved ordinary reduced tangent lives in its original donor + its designated receiver components, with unchanged donor component. Receiver ordinary columns and unmatched donor columns fixed. The combined physical matrix after ordering donor slabs before receiver slabs is block triangular, with donor original blocks diagonal and receiver original blocks diagonal, and off-diagonal movement blocks only on the chosen injective assignments. Each donor kernel image lies exclusively in its own assigned receiver quotient. Distinct assigned recipients are in distinct direct slab quotient coordinates, so their repaired dimensions add exactly, not inferred independent arbitrary off-diagonal entries. Each assigned receiver transfer fills its entire actual gamma-dimensional cokernel. All original donor blocks are full; all receivers repaired; restoring fixed A⊗S proves true parent full A B C. Thus upper ordinary critical rank proved for all stated even A=2k, B>k(4k−3), C=B+2k−1. By adding further ordinary marks all larger r full.

## 4. Lower caveat and exact perfect neighboring contrast

This proof alone does NOT prove lower adjacent r_-=r_+−1 for k>2. If one distributes lower count similarly with h_-=h−1 B+1 slabs and others B, each excess donor is saturated full and its raw excess B+2k+2h_-−3 exceeds its basic ordinary radial-relation count B+1 by 2k+2h_-−4. Those additional actual kernel directions would need proof; no extrapolation from upper closure to lower. There can also be more receiver slabs than donors. Existing external exact lower results may be consumed only if verified for these precise ordinary ranks, otherwise unresolved. For k=2 the earlier full B+3 theorem already proves both adjacent ranks.

For contrast the separate elementary neighboring perfect family C=B+2k−2 has ratio exactly kB. Putting B ordinary in every binary slab yields local CP0886 equality high rcell=B,q=2k−2 and u=(k−1)B, saturated full and raw equals ambient. Direct simultaneous nonempty local rank opens give full parent at exact perfect raw rank kB, hence all ordinary ranks by subset/superset monotonicity. This is straightforward existing-style count, not counted as a new difficult transfer or novelty.

No dependence on Friedland/H3 complete proof, no finite-only extrapolation. Parent minimum A=2k can be arbitrarily large (B selected≥A), so this is a genuine ordinary upper family beyond fixed min4, while not arbitrary format. All source probe logic uses accepted three-column true actual paired construction. No new numerical tensor scan required; arithmetic replay below checks upper donor/receiver, assignment and extra-column packing budget, not a rank computation.

## 5. Arithmetic reproduction

```python
cases=0
for k in range(2,25):
 for B in range(k*(4*k-3)+1,k*(4*k-3)+18):
  A=2*k; C=B+2*k-1; D=A+B+C-2
  r=(A*B*C+D-1)//D
  h=r-k*B
  assert h==(k+1)//2 and h>=k-h
  ud=(k-1)*B+h-1
  ur=ud+1
  rd=B-1;qd=2*k-2
  assert 2*ud>=rd*qd
  gamma=B*(2*k-1)-2*ur
  assert gamma==B-2*h>0
  other=r-(B+1)-B
  assert other>=(k-2)*B
  assert B*(2*k-4)==2*(k-2)*B
  assert h*(2*B*C)+(k-h)*(2*B*C-gamma)+(k-h)*gamma==A*B*C
  cases+=1
print('upper arithmetic cases',cases,'PASS')
```

Actual Python stdin exited 0:
```text
upper arithmetic cases 391 PASS
```
No claim rank from arithmetic.
