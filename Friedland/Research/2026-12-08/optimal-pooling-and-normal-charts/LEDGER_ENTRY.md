<!-- optimal-pooling-and-normal-charts-20261208 -->
## 2026-12-08 — Optimal actual receiver pooling, closed donor capacity, and shared normal slots

M (general paper proofs, independently reviewed at final source hashes),
C (executed exact modular, rational and integer controls), O (assigned
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2` remains
OPEN). [Complete continuation and file guide](Research/2026-12-08/optimal-pooling-and-normal-charts/README.md).
Historical baseline main `92cfeb06a45f9012445cc0b36f3b261a6b75b287`.
The completed but previously untracked uniform-collision-receivers package
is archived separately as PRIOR work; its eleven-fourteenths tail and
five-slice theorem are not counted again as new results. Its original
manifest and bundle verifier passed after the copy. The concurrent
exchange-symmetric-pencil commit `4395269aae5d61bfcb4ab46792bbdde0b3dc9ccb`
and the later exchange-deletion-incidence commit `ce07937ac4a9ef888341b69c2840fbc3ba2a75ef`
were read and preserved before append, together with other-problem changes;
see [reconciliation](Research/2026-12-08/optimal-pooling-and-normal-charts/CONCURRENT_RECONCILIATION.md) and
[deletion-reserve addendum](Research/2026-12-08/optimal-pooling-and-normal-charts/CONCURRENT_DELETION_ADDENDUM.md).

The subsequent protected-pair refinement at `b09307fae8336bb9cb4f2863471c926f55aded2b` was also read and preserved;
[latest comparison](Research/2026-12-08/optimal-pooling-and-normal-charts/CONCURRENT_LATEST.md) records its sharper sparse-support gain and still-open dense mixed case.

### Actual external arms attain the optimal tagged-pair demand

[Receiver proof](Research/2026-12-08/optimal-pooling-and-normal-charts/tagged/PROOF.md),
SHA256 `2eb3529bc56a5de2735d036b3382444891bd46cb4374856a3f03c31658040525`:
for v>=1,3|m,m>=6v,t=m+v,E0=m(m+2-2v)/3-(m+v), every e>=0 actual
additional external first arms give generic conormal dimension [2v-3e]+.
Any w=ceil([2v-3e]+/2)=max(0,v-floor(3e/2)) designated disjoint pairs
of external labels supply injective tagged cross equations with ONE
common actual u per pair. This w is minimal by the universal dimension
count; no generic independence is assumed for that lower bound.

The existing width-six anchors leave two-dimensional K_i with injective
actual evaluations L_i into C^3. Two pooled rank-one long pairs connect
three anchors; the same L_2 in both equations and zero triple-plane
intersection kill all six residual dimensions. For odd e, the last
arm connects TWO remaining anchors, leaves one line projecting
injectively to either anchor, and one existing tag kills it. Thus exact
corank and optimal pair demand hold at one actual specialization, with
no lost final scalar equation. All sector ranks and plane conditions
intersect in the same irreducible actual-factor space. Specified tags
can lie in the base E0 labels since E0>=2v>=2w.

For a=3G+2D with heterogeneous receiver v_g, e_g=r-m(m+2-2v_g)/3>=0,
the actual collision-transfer criterion now requires total donor pairs
at least sum_g max(0,v_g-floor(3e_g/2)), retaining each donor's original
2<=p_i,2p_i<=t_i<=m and r-t_i>=m(m-t_i)+p_i. This is a conditional
critical-rank theorem, not a proof of allocation feasibility for every
odd square. In the already known (27,36,361) example the same own-point
allocation now uses p_i=7, supply21 instead of the old required28.
No newly solved numerical format is asserted.

### Closed elimination of ALL donor point and pair variables

[Capacity theorem](Research/2026-12-08/optimal-pooling-and-normal-charts/tagged/DONOR_CAPACITY.md),
SHA256 `78f7d7552ac0e744933230ff88dffe0ad8f7d791c5e366ec79ea6bf69bc14f18`:
put H=m^2-r,h=m-1,T=r-sum_g(m+v_g),tau=max(4,ceil((H+2)/h)),
p0=min(floor(tau/2),h*tau-H),delta=floor(tau/2)-p0. Feasibility is
tau<=m and Dtau<=T<=Dm. For nl<=S<=nu define
F(n,S,l,u)=(S-o)/2 with
o=max(S mod2,n(l+(l mod2))-S,S-n(u-(u mod2)),0), and F(0,0,l,u)=0.
This is the exact maximum sum floor(t_i/2) over interval counts of
total S, proved constructively by minimizing the number of odd counts.
If delta=0, Pmax=F(D,T,tau,m). Otherwise j=min(D,T-Dtau),
Q=T-(D-j)tau and Pmax=(D-j)p0+F(j,Q,tau+1,m), with j0 giving Dp0.
Only t=tau can lose capacity; a one-point exchange activates donors
without reducing supply. No integer search over donor variables remains.
For the specified receiver choices, feasibility plus Pmax>=sum w_g
is exactly the donor gate. Failure is not a defectivity proof.

### Actual projected-normal image dimension on a general arithmetic region

[Normal proof, Section11](Research/2026-12-08/optimal-pooling-and-normal-charts/normal/PROOF.md),
SHA256 `a91ceb758f2faa782736148dac3189eafb0d224014526521538171a7a9d1a889`:
p,k>=1,q>=w>=2,d=p+q,dim B=k+w,t=dw-q. For generic fixed actual
rank-one pairs spanning P and generic fixed y*, the image of
Y->ev_y*((P+A tensor Y)^perp), Gr(k,B)-->Gr(q,A*), has dimension
**I=min(kw,pq)** whenever **q-gcd(q,w)<=w(w-2)**. This includes every
w<=q<=w(w-2)+1 for w>=3 and q=w*l,1<=l<=w-1, for all p,k.

The literal common rank-one basis and normalized differentiation give
D_alpha,j=ell_alpha tensor sum n_i a_ji-(ell_alpha,i n_i)_i tensor sum a_ji.
Zero-sum actual lifts spanning U_j,dim U_j<=w-1, realize arbitrary
ell_alpha tensor v_alpha,j with shared ell_alpha. One positive rational
Vandermonde list and consecutive q-cell root intervals in w-cell slots
give min(kw,pq) independent rows. The gcd bound keeps each root within
w-1 slots; q>=w prevents repeated normals within a slot. A nonzero
minor at ONE factor tuple gives the generic fixed-pair quantifiers.
The earlier direct-block lower bound remains a lower bound outside its
exact range. The new theorem alone does not solve arbitrary square
tensor allocation, and (w,q)=(3,5) is not covered for all p,k.

### Uniform cut feasibility and the exact scalar obstruction

[Cut/quiver proof](Research/2026-12-08/optimal-pooling-and-normal-charts/cuts/PROOF.md),
SHA256 `049a4b259e7aa9548d5f87cfc4d89e7a63c487a5d4c88982c67cc7d09e89baf2`:
EVERY square critical budget 3<=a<=m admits an integral allocation
passing every unrestricted label-subset cut with the exact generic
actual capacity min(H,k(2m-k-1)),k<=m. The flow has label capacity
2(m-1), label-axis capacity m-1 and axis demand H=m²-r. All mincuts
reduce to r>=m and2r(m-1)>=aH, automatic at the critical ceiling.
The excluded family a3,m2s+1 also passes all cuts although true generic
rank is3s+2 rather than3s+1. Thus these counts alone cannot prove
actual scalar tangent independence.

For actual selected U_i inside V_i of total dimension aH, invertibility
of sum x_i tensor U_i is exactly Hom(M,N_x)=Ext1(M,N_x)=0 for the
inclusion-star quiver. Weight(-a;+1,...,+1) membership in the orbit
semigroup at THIS actual representation is the scalar determinant
condition. Semistability only supplies a positive multiple of the
weight, hence a matrix blowup. Specific orbit saturation is still
required. At a>=5 the faithful inclusion-star has at least five leaves,
zero annihilator and wild path algebra, so the cited tame-quotient
theorem is not automatic. The old slope-torus scalar/ncrank gap is
inherited. The actual 3x3x3 control has common two-space Sym²/R and
sum dim(U_i intersect W)>=7>6, missed by all label cuts.

### Verification and scope

Independent final-hash symbolic reviews cover both positive geometric
proofs and the donor arithmetic formula; root independently reviewed
the new cuts, actual derivatives, quantifiers and dependency interfaces.
Root replayed final donor controls including the unreduced1014x972
matrix of rank972 overGF1009; both primes1009/1013 use the SAME integer
anchor recipe and pass all odd-e/cross-sector controls. Rounding and
packing338000cases; capacity3159parity-DP and1613100original-capacity-DP
comparisons. Deterministic normal controls:96literal finite-field
systems and4exact rational raw solves, all entrywise equal to the
slot construction. Cuts:33226critical arithmetic,175integral flows
with allsubset capacities,500exceptional counts,8actual Hom controls.
Finite checks supplement the universal proofs. The auxiliary generic
normal specialization rank35 instead of36 overGF1013 is retained with
its entrywise-agreement result, not silently resampled; the deterministic
main construction is independent.

History replay:334ledger headings,1187distinct Markdown destinations,
1322archived aliases to1105unique bodies,41chat catalog blobs; zero
source identity errors at92cfeb0. This is complete indexed integrity,
not independent reproof of all history or worldwide literature coverage.
Primary sources and exact limitations are in
[literature audit](Research/2026-12-08/optimal-pooling-and-normal-charts/HISTORY_AND_LITERATURE.md).
No new active Lean module, official submission, or geometric Lean
verification is part of this continuation. The concurrent ExchangePencil
candidate and earlier exact-commit CI are kept at their own status.

**Remaining:** prove receiver allocation feasibility at every remaining
odd critical format, remove divisibility/base-width restrictions, connect
normal image results to all needed actual maps, prove uniform scalar
noncancellation (including the concurrent reduced exchange jet), and
formalize the geometric chain. The original parent remains OPEN.
