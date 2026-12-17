# Early H3 row: earliest short certificates and first-width propagation

Fix strict rectangular H3 and L=a+b−2. Inputs:
G59 at 7b3cb38197821eb350e5b4a026cf849e086df344,
short-third-two-width-repair-and-seed-atlas;
short dispatch at 1143b1e84bb5064a036af022f064d35b68c583e2,
complete-short-axis-and-unbounded-ratio-three;
early-row dependencies in frozen 406860f integrated proof.
No Lean/GitHub, and no use of width-free THIRD.

## Earliest certificate: why its first-order computation lifts
Over F_1009, fix the generated x_i,y_i with first coordinates 1.
The R products x_i⊗y_i are independent by the radial rank check.
Let W be their annihilator, dim E. The image of all third-arm
velocities is the radial span tensored with the entire third space,
regardless of chosen z_i. Therefore the actual quotient tangent
transposed is the map on E×c covector coordinates whose block
at label i is M_i applied to the linear combination z_i of
the c columns. The L rows of M_i are evaluations in the two
pair tangent arms against a basis of W. Skipping the first
coordinate in each arm is exact because those coordinates of
x_i,y_i are 1 and the radial product already vanishes on W.

Partition the R labels in c groups as the code does. Set
z_i(ε)=e_g+εζ_i for i in group g, where ζ_i is the generated
integer row. Then the specialized quotient matrix is exactly
A(ε)=A₀+εA₁ over F_1009. A₀ is block diagonal with stacks
A_g=[M_i:i∈g]. If B_g spans its right kernel and K_g its left
kernel, the compressed first derivative has block
  K_g[(ζ_{i,j} M_i) stacked over i∈g]B_j.
The computed zero diagonal is legitimate: for each i in g,
M_i B_g=0, hence the g,g block is actually zero. The code's
block loop is precisely this formula. All kernel/quotient
bases are obtained from finite exact elimination and rank
checks; arbitrary lifted nullspaces are not presumed equal.

If the compressed map is injective, choose row and column
bases with A₀ pivot block invertible and other blocks zero.
Elimination over F_1009[[ε]] gives on the residual block
ε(KA₁B)+O(ε²): corrections via both off-diagonal blocks start
at order ε². Use a maximal nonzero compressed minor; the
corresponding full minor has nonzero leading coefficient at
order dim ker A₀, after the invertible basis changes. Therefore
the *actual tangent* is full rank over F_1009(ε), since
the radial arms fill exactly the removed space. In particular
some untransformed full tangent minor is a nonzero polynomial
over this field. Use the same integer product factors in the
original, uneliminated matrix; its polynomial minor is nonzero
over characteristic zero because a finite-field coefficient
is nonzero. There is no need to find a working ε in F_1009 itself.
This proves the claimed seed and subsequently the bounded grid
by polynomial interpolation of the ordinary, unperturbed family.

The earliest ten seeds outside b≤3a at a≤8 independently replay
byte-identically after sorting. plateau.py independently scans
the finite width bound for a≤10 and matches all 39 actual base
keys; the 29 at a=9,10 use archived exact rank logs, not re-solved
here. The b≤3a theorem uses a separate pinned actual allocation
or 558 normalized rank certificates; this bridge applies to
that same first-order matrix convention but is not its full replay.

## Correct critical widths and assembly of the early row
For κ=c−b fixed between 1 and a−3 write D=a−2−κ and J=a+κ−2.
The deficit S=ab−2R is the greatest integer of parity ab
not exceeding abD/(2b+J). Along each b parity this bound
strictly rises with limit aD/2. The first b reaching an
allowed integer S is the parity round-up of SJ/(aD−2S),
or the first admissible width. The initial deficit possibly
−1 is covered by that first width. This captures simultaneous
jumps and the first width of the last plateau. Since the
positive denominator is integral, all starts are within
max(first width, aDJ/2+2). G59's +2,+2,+a propagates the
tangent witness within each plateau: indeed fixed S gives
R(b+2)−R(b)=a. One does not propagate at a jump or identify
this with constant-R projection of the third factor.

The G59 hard-parity correction uses a shared actual tilt:
per-row map of corner coefficients is arbitrary before
quotienting by old incidences, so rank conditions give
opens on one raw irreducible space. For a low and matched
high, an old reserved edge cannot touch the low and has
only one matched-high endpoint. The low incident labels and
the k incident labels other than the reserve at the high
are disjoint and span the whole second factor jointly,
since 2k≥b. Consequently one may move along an intersection
vector having coordinate 1 at the high's reserve edge, without
changing either reduced row map. This verifies nonzero
coupling by the literal quotient normalizations, not merely
the deficit budget. At the same actual configuration,
the low-by-high leakage matrix is diagonal because each
reserve edge enters only its intended low. Restore nonzero
η then ε; the enlarged quotient rank and the old-core full
rank are separate nonempty opens in the same raw parameters.
This is the width-lift connection using pinned G59 actual
corner row equations. No numeric extrapolation.

The short partition is a≤10 (G59), 11≤a≤13 (G60),
14≤a≤62 (packet and two supplements), 63≤a≤580 (SHORT_63_PLUS),
and ≥581 (large-short theorem with independent overlap through
1017). These seams fix a; the width lifts never cross those
first-axis boundary values. c=L is not in the short proof;
use the separate literal boundary matching/odd construction.
The next exact integer gaps c−L=1,2,3,4 use respectively
FIRST_GAP, SECOND_GAP, THIRD_GAP, FOURTH_GAP at their pinned
86a6ee84, 6ca201c9, 141001c1 and 43bae360. FOURTH_GAP borrows
the packet lemmas of THIRD_GAP, not its dimension theorem.
Nothing here adds a claim for c=L+5. These four positive gaps,
the diagonal geometry, G60 and the large-axis geometry are
retained pinned proof inputs; the proof supplied here closes
the normalized finite-field lift and the prescribed width
scope, not an independent rederivation of early row in full.
