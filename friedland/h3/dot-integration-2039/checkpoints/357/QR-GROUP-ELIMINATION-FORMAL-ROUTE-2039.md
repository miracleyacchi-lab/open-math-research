# Exact QR distinct-block group elimination: avoid dense inverse replay
Status: source/math only. Not an accepted Lean theorem, no new rank run.
Uses V24 §7.64–65 original private row motion, NOT common-dx raw alias.

## 1. Physical source reindex
For one distinct ordered pair (a,k,n,H,s,m,G,t,false), reserve local
marked column 0 iff s=1, mark row 0 belongs only to source; target
marked owner uses row 1 iff t=1. Let U=(bottom rows k..a-1)×(nonfixed
source columns s..n-1) be precisely the physical free cells. Let I be
the actual residual group label set, |I|=a*n-H-s−|U|. The source ordinary
marks are indexed by U⊕I (this is a bijection to the actual labels, not
a repeated owner). The source ordinary point of u=(i,h)∈U is e_i⊗f_h.
For each nonfixed source column h, partition the ordinary group leaders
into I_h, and assign a disjoint subset of bottom coordinate indices
of that column to each g∈I_h. Non-assigned bottom coordinates are
permitted if I_h is empty. A leader g in column h is the actual point
(-Σ_{u assigned g}e_i + Σ_{v∈S_g}e_v)⊗f_h. S_g is a nonempty subset
of the actual top owner rows; in the shared-top variant it includes
one common row v0, while remaining supports are disjoint, with at
most one empty remaining support. The marked source col0 can instead
have z independent bottom coordinate ordinary leaders e_i⊗f0.
These are true original marks, and the fixed mark e_0⊗f0 is separate.

Define Q_{g,u}=1 if u is assigned to g, 0 otherwise. The actual source
matrix on free cells has rows U⊕I and is literally A0=[Id;−Q], including
col0 leaders (zero Q). The full local augmented interpolation formula
on actual rows is
    A0 X + Y B + Σ_h l_h C_h = T,
where B is the receiver's actual ordinary+fixed radial matrix, and
C_h are exactly the allowed original correction coefficient matrices
on ordinary B-arm (A-arm only same block), private B-arm, private
A-arm for the owner of the receiving marked column. The real source
free variables and the receiver auxiliary radial variables can be
chosen independently by source/target block.

Let J(T)_g = T_g + Σ_u Q_{g,u}T_u (actual group row sums). Then JA0=0
and any T with zero J is A0 times its U rows, exactly. Thus if
projected corrections and auxiliary B rows fill I×D (D=all actual
receiver Cartesian cells) the full original local ambient map is onto.
Proof: choose a projected solution Y_I,l, place Y_I only in genuine
leader rows, set X to remaining nonleader rows, group sums determine
all leaders. This is source draft QRGroupedRowElimination2039.lean.

## 2. Exact physical unit-group corrections
Each assignment is disjoint, so J applied to an ordinary DY motion
of u assigned g gives the elementary g row multiplied by actual
e_i⊗f_j. Each ordinary DY motion of leader g gives that one g row
multiplied by actual x_g⊗f_j. For every nonshared top row v∈S_g,
actual private source cell (v,h) is uniquely occupied by that leader's
source factor entry (all others vanish at this cell; ordinary bottom
basis labels only). Its private DY maps to owner's actual e_v⊗f_j,
so J gives exactly the unit g row at that physical target cell.
Ordinary leader DY + assigned bottom DY − nonshared support DY then
gives the shared physical top row when it is used. No shared source
cell/private correction for that common row is used.

For marked source col0 leader e_i⊗f0, ordinary DY gives row e_i,
and its own private actual cell (i,0) gives owner0 row e_0.
No other leader has a nonzero entry there. If target marked and
v=its true owner row belongs to a unique nonshared top support
S_g, the same actual private source cell (v,h) allows the ORIGINAL
private DX into target marked B-coordinate f0, giving every e_i⊗f0
as a unit g row (the fixed mark e_v⊗f0 is auxiliary radial anyway).
The shared-top method is restricted to unmarked receiver, so does
not assume shared owner motion. All claims concern DISTINCT blocks;
same-block source/receiver cannot be independently assigned and
must use separate geometric/certificate proof.

Thus there is a true finite set good_g⊆D of accessible unit
coordinates in the projected group row, with every such elementary
matrix in the span of the *actual* projected C_h. It is the
assigned bottom+top-support physical row strips × all receiver cols,
enlarged by full marked col iff the corresponding unique actual owner
is present; marked source col0 groups get only their two rows.

## 3. Polynomial receiver span; no arbitrary quotient
Let F be the one actual fixed target mark if t=1, empty if t=0.
The target ordinary real labels are q=a*m-G-t. Suppose
    |D minus (good_g union F)| ≤ q   for every group g.
For each g separately, use distinct actual coordinate rank-one
points to cover every complementary cell not in good_g or F.
Fill remaining ordinary labels arbitrarily. The actual receiver
radials and the good_g coordinate directions then span D.
Every such map is a matrix of polynomials in the same receiver
rank-one factor variables, with fixed mark held literally fixed.
Finite common polynomial surjectivity, already accepted in
FBCommonPolynomialSurjV3, gives one receiver tuple spanning all
groups simultaneously. At that single tuple solve all projected
group rows using genuine good_g unit directions and true B radials.
Section1 lifts to an actual local interpolation solution, no dense
error inverse and no artificial independent target data.

Draft QRGroupedTargetPoly2039.lean constructs per-group coordinate
witness via an actual embedding of the complement into ordinary
labels, then common polynomial surjectivity. A separate radial rank
sample uses the obvious actual coordinate basis subset of length
q+t not exceeding a*m; fixed mark is not repeated. Global ambient
slices and radial slices then share one evaluation by the generic
QRCommonDoubleSupport2039.lean draft and accepted
FBBlockSupportedCommonAmbientV3 theorem.

## 4. Relation to old arithmetic gates
The earlier grouped/private/shared top capacities exactly ensure the
complement cardinality ≤q for every group:
- unmarked receiver: |good_g|=effectiveRowSize*m≥G;
- marked receiver, no marked-row support: |good_g|≥G and good_g∩F=∅;
- marked receiver, unique marked-row support: |good_g minus F| =
  a+effectiveRowSize*(m−1)−1≥G;
- marked source col0: two physical rows, distinct target fixed row
  excluded (if marked), capacity 2m≥G.
Simple grouped same-block proof from prior manuscript is not covered here.
The exact local source label counts and all actual coordinate
embeddings must still be formalized. The prior 607/791 mathematical
gate list includes some same-block cases, and this note does NOT
automatically promote any to Lean. Use true finite literal gates
and actual source/group row identities, not arbitrary rank assumptions.

## 5. Global connection and literal 596
QRLayoutRoster5962039.json precisely maps 594 old table + 2 special
all-marked layouts to 804 prior bank keys (175 same,629 distinct);
121671 ordered block instances and actual b/E/r counts checked
arithmetically without rerunning rank. QRBlockLayoutCore2039.lean
draft gives actual physical coordinate and ordinary dependent-sum
labels. Once local interpolation and target radial spans are proved,
global supported polynomial operator applies once to all actual
blocks, followed by floor's fbActualOrbit_of_full_ambient2039
generic source chain (not yet accepted). Then original
qrNumericalOrbit_to_poly2039 is already accepted, and geometry's
final exact native same-peak QR consumer is already accepted.
No unconditional offer or new official cut yet.
