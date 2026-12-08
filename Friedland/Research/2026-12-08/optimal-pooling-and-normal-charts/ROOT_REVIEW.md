# Root mathematical and integration review

2026-12-08 JST. The original conjecture and assigned square parent remain open.
This records symbolic checking of the new arguments, separately from finite
controls and historical source integrity. No claim of geometric Lean verification.

## Frozen primary proofs

| File | SHA-256 |
|---|---|
| tagged/PROOF.md | 2eb3529bc56a5de2735d036b3382444891bd46cb4374856a3f03c31658040525 |
| tagged/DONOR_CAPACITY.md | 78f7d7552ac0e744933230ff88dffe0ad8f7d791c5e366ec79ea6bf69bc14f18 |
| normal/PROOF.md | a91ceb758f2faa782736148dac3189eafb0d224014526521538171a7a9d1a889 |
| cuts/PROOF.md | 049a4b259e7aa9548d5f87cfc4d89e7a63c487a5d4c88982c67cc7d09e89baf2 |

## 1. Receiver lower bound, odd final arm, and joint parameters

The dimension lower bound is universal: an original full tangent in
3 by m by m has dimension at most 2m+1, including at degenerate factors,
and an external first arm has dimension at most three. Substituting
t=m+v and E0 gives 3m^2-t(2m+1)-3(E0+e)=2v-3e.
Thus the construction proves generic equality rather than merely an
upper bound at a particular block arrangement.

For three anchors the same L2 occurs in both pooled equations. Vanishing
forces its value into U1 intersect U2 intersect U3; after that, the
injectivity of each Li kills all three kernels. The root supplied the
two-anchor odd-e repair: a final pooled arm is onto a three-space from
a four-space, leaving a line which injects into either anchor kernel.
One existing tag on either anchor kills that line. This realizes both
the expected conormal dimension and the minimal tagged demand at the
same factor tuple, avoiding a weaker intermediate specialization.

The independent first-factor transformations of different anchors prove
nonemptiness of the plane-intersection open on the same irreducible
block factor space as all finite cross-sector conditions. Their product
is a nonzero polynomial. It would be invalid to assume a single frozen
numerical cross witness survives every transformation; the proof does
not do that.

For prescribed pair labels, choose the base E0 labels to include all
2w tagged labels. E0>=2v>=2w permits this. The remaining e labels are
used for the pooled arms. External labels have the same role in the
original statement, so this is a legitimate relabeling; it does not
extend arbitrary previously fixed numerical factors. The multiple
receiver/donor argument intersects opens in the common unrestricted
long-factor space. Donor first-slope equalities do not affect a
receiver's first-only equations. These are the exact interfaces in
the frozen collision-transfer theorem.

## 2. Exact elimination of donor variables

The donor saturation inequality r-t>=m(m-t)+p is exactly
p<=(m-1)t-(m^2-r). Requiring p>=2 and 2p<=t gives precisely
t>=tau=max(4,ceil((H+2)/(m-1))). Above tau, the linear capacity is at
least m+1, and therefore at least floor(t/2) for t<=m. Only tau can
lose capacity.

For the parity optimization, the number o of odd entries must have
the parity of S and be at least both lower-end and upper-end deficits.
The stated maximum of these bounds has the correct parity and lies
between zero and n. For that parity assignment, the allowed endpoint
sums bracket S and have its parity; increasing entries by two constructs
the optimum. The endpoint l=u odd, l=u even, n=0 and tau=m cases are
handled. When delta>0, activating a donor at tau gains at least one,
while taking one point from an already active donor above tau+1 loses
at most one. The finite exchange reaches the stated maximum active
count j. This proves the closed formula, not just an upper bound.

The necessary-and-sufficient statement is about satisfying this donor
construction's inequalities for chosen receiver data. A failed gate
does not prove tensor defectivity. Finding valid receiver choices for
every unresolved format remains open.

## 3. Actual normal differential and shared slots

The root derived the general row formula from the literal product
annihilation equations. For a graph deformation Y=graph(epsilon S),
the quotient of f_i+a_ji is f_i-epsilon S a_ji. The derivative row is

    ell_alpha tensor sum_i n_i a_ji
      - (ell_alpha,i n_i)_i tensor sum_i a_ji,

where ell_alpha dot n=0. The target normalization changes only an
invertible coordinate choice and does not change rank. The unlifted
products annihilate the derivative in their directions. No independently
chosen normal spaces replace these actual equations.

Zero-sum lifts kill the second term. If A_j is onto U_j and A_j 1=0,
then A_j restricted to ell_alpha-perp is onto whenever ell_alpha(1)!=0;
subtracting a multiple of 1 gives an explicit preimage. The m_alpha,j
are separately free for every row while ell_alpha is shared by roots.
The common rank-one basis remains independent for every such choice.

The root supplied the consecutive-cell slot construction. For a root's
q-cell interval, its starting residue modulo w is at most w-gcd(q,w).
The stated inequality therefore bounds occupied slots by w-1. Any
single slot contains at most w consecutive residues modulo q, which
are distinct since q>=w. A single Vandermonde list gives independence
within each slot; independent lift coordinates give independence
between slots. This produces exactly min(kw,pq) rows at one actual
factor tuple. Clearing denominators and taking a nonzero coefficient
in Grassmann chart variables gives the required generic fixed-pair
statement. Characteristic zero identifies generic differential rank
with image dimension.

The w=2 endpoint gives q=2. The stated q lists for w=3,4,5,6 agree
with the gcd condition. No assertion for all p,k at w=3,q=5 is made.
The separate direct-block lower bound is retained as a lower bound,
not upgraded to equality outside its proved range.

## 4. All subset cuts and quiver scope

For a fixed k-label subset, the selected long factors give a row/column
union of dimension k(2m-k). The remaining radial products project
generically to independent products up to the complementary capacity
(m-k)^2. Subtracting the radial intersection gives the exact formula
min(H,k(2m-k-1)). A finite intersection makes it hold for all subsets
of a single generic tuple. This formula is not imposed on intentionally
degenerate long factors.

The integral flow proof reduces all mincuts to tH<=r min(tc,2c).
For t=1 this is r>=m; for t>=2 it follows from 2rc>=aH. At the critical
ceiling both hold, including the known excluded family. Bounds d_ij<=c
and each axis total H imply every subset capacity. They do not furnish
independent actual columns.

The selected-square equivalence follows by selecting a full-rank set
of original columns. A quiver homomorphism M to N_x is uniquely
determined by F:V to A* with F(u)(x_i)=0, exactly the dual kernel.
The Euler pairing is aH-sum n_i=0. The semistability and orbit-semigroup
claims explicitly depend on the primary Chindris and Chindris–Kline
theorems. The faithful star action has zero annihilator and at least a
leaves. For a>=5 it is wild, so the cited tame-quotient sufficient
theorem cannot be invoked automatically. This does not prove actual
orbit nonsaturation or rule out direct scalar determinants.

For 3 by 3 by 3, generic long pairs are projective frames. Their
normal form gives the actual common two-space Sym^2/R in all V_i.
The lower bound sum dim(U_i intersect W)>=7>6 proves an all-subspace
obstruction while every label subset cut remains feasible. It is a
control in the conjecture's explicitly excluded family.

## 5. Executed checks, retained failures, and formal boundary

Root independently replayed the final donor dense verifier and the
closed-capacity dynamic-program comparison after copying the frozen
sources. Root also replayed the deterministic normal raw systems and
the cuts/Hom control from the integration tree. Counts and exact outputs
are saved in the respective JSON reports. The raw donor global matrix
is 1014 by 972 with rank972 over GF1009; the normal verifier passed
96 finite-field systems and four exact rational solves.

The auxiliary general normal specialization which lost one rank over
GF1013 is retained with its full entrywise-agreement outcome; it was
not silently resampled. Main deterministic construction does not use
that specialization. Reports distinguish this event from a failure of
the universal theorem.

The prior completed uniform-collision-receivers package is imported as
prior work, without changing its proofs. Its bundle verifier was rerun;
its old full-project CI evidence applies only to its stated exact commits
and recorded inputs. The current static preflight passed at the
integration starting tree (266 active modules, Lean4.33.1), but it is
not a Lean build, kernel replay, or axiom audit. This bundle introduces
no active Lean file. All new geometric claims retain paper-proof status.

## Conclusion of review

The new results are valid under their explicitly stated hypotheses and
frozen dependencies; no mathematical gap was found in the reviewed
arguments. The remaining global receiver allocation, width residues,
actual scalar determinants, and geometric formalization are stated as
open obligations. Neither a full-conjecture solution nor worldwide
literature priority is asserted.
