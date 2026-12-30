# Exact original V.4 record assembly into the flexible polynomial row bank

Scope: exactly original V24 §§7.63--7.65, including the six-mark V.4 last
three literal rows and the original broad Q/R physical ordered-pair family.
This is an explicit mathematical/Lean implementation route, not a claim of
whole FB, FA, or official root closure. The native common-dx bank is strictly
stronger at the original split chart; see the separate pinned obstruction.

## 1. True coordinates, labels and full local matrices

Let A have basis indexed by first-axis coordinates, B split into actual
column blocks B_j of widths n_j, E_j their quotient heights. Each marked
block has exactly one fixed actual mark, chosen in its own first B coordinate
and one of the distinct first k A-coordinate rows. An ordinary source block
has N_j=a*n_j-E_j-s_j true product points (s_j=0 or1 fixed mark). Over each
block all ordinary first coordinates and within-block second coordinates
are free independent variables. Same-block ordered pair tests use the SAME
variables on both sides, not two unrelated copies. Distinct marks' row labels
can be permuted in any pair test among the first k coordinate rows; this is
an actual coordinate relabeling, not a new rank claim.

Literal record cells are: the k marked A rows times all nonmarked B columns;
the remaining A rows times all marked B columns; and offdiagonal marked row
/marked column cells. Fixed radial mark cells are excluded. All other cells
are FREE. In each block the free cells are exactly i≥k, j≥s_j. There is a
literal bijection between the ambient coordinate cells and the disjoint
union of fixed radial mark cells, real record cells (HighRealRows2227), free
cells. The physical label set consists of all ordinary product labels plus
fixed marks (cardinality r); cardinal-equivalences give the original Fin r,
Fin a and Fin b without changing any product.

For source block s and receiver block t, use the exact integer-polynomial
ambient interpolation matrix defined and certified in the prior
FBIntegerAugmentation/FBAugmentMatrix/FBAugmentLift route:

  A0 X + Y B + sum_l lambda_l C_l.

A0 uses exactly source free-cell product entries; B uses the full receiver
product row matrix including its fixed mark if any. C_l is one of the four
literal correction types, each an outer product of a source vector and
receiver vector:
  - ordinary source row delta times x_label⊗receiver f_j (B velocity),
  - same-block ordinary source row delta times e_i⊗y_label (A velocity),
  - an exclusive cell product column times e_owner⊗receiver f_j,
  - an exclusive cell product column times e_i⊗owner's marked f_0, only
    in the receiver block containing that owner mark (i≠owner).
The last two are precisely independent direction changes of that private
record row. The selected certificate rows are genuine subfamilies. If a
physical direction were repeated, add its coefficients; no artificial
extra velocity. `augmented_enlarge_corrections` is the generic algebraic
extension from selected to full family (source candidate), not a new rank.

For each actual pair, the fixed GF1009 inverse/pivot cert proves the ambient
formula onto at a specific integer coordinate sample, lifted to complex
by the verified generic FBAugmentLift. Two pairs 02/04 fully strict/type/K
verified; remaining original 17 types generated from the frozen exact
ledger but not yet accepted. The fixed ledger includes the d=0 cases. Every
block's true full radial row rank (including fixed marks) is also checked
at its literal witness. No generic row-space assumption.

## 2. One common actual split tuple without matching pivot choices

Each local ambient map is a polynomial matrix on the one full independent
ordinary-factor variable space (using the source/receiver block projections).
Every pair-specific fixed witness lifts to an evaluation of the full tuple:
fill other blocks arbitrarily; for same block the fixed data are literally
identical. Include every block's full actual radial matrix among the onto
conditions. A generic common-open lemma proves simultaneous onto:
for each witnessed matrix M_i(x_i) choose one field right inverse R_i
(at that sample only). det(M_i(X)·C(R_i)) is a nonzero polynomial because
its value at x_i is 1. Product of these finitely many determinant polynomials
is nonzero; choose one actual evaluation making it nonzero. Then each
M_i(X) is onto as its square product with R_i is invertible. No pivot
reuse between different pairs is assumed. `FBCommonPolynomialSurjV3.lean`
formalizes this generic lemma (strict PASS reported; independent K/type
pending at time of this note).

At this common actual tuple choose for each receiver t a true quotient F_t
with its kernel exactly the product-row span and onto its E_t-dimensional
coordinate target. The quotient maps' direct sum F0 is an actual full
annihilating quotient. Project the ambient local interpolation through F_t:
choose an ambient preimage of any desired residual error row by onto F_t,
apply the ambient augmentation, and multiply by F_t^T. The Y B term vanishes
since B F_t^T=0, and the free-cell term is A0 times the projected X values.
The selected witness J/F bases never need to be common or even defined over
this generic tuple. `FBLocalAugmentationQuotient` is the source-only generic
lemma for this exact projection.

## 3. Exact slope interpolation on the genuine global parameters

Use the weaker flexible row polynomial chart (shared with FA:
QROriginalWeakRows2039, `qrFullOwnedPoly2039`, `QROriginalOrbitSeed2039`).
For each private record row owned by i, the column representative is
   x_i⊗dy_row + dx_row⊗y_i,
with two independent direction vectors for this PARTICULAR row. At the
coordinate base one summand is zero and the other is exactly its record
cell. For a B-private row set dx=0, dy=that nonmarked B coordinate vector;
for an A-private row set dx=that tail A coordinate vector, dy=0. Shared
rows are the literal fixed x_i⊗y_j (i≠j). This is polynomial in the actual
marked factors and directions. It does not impose common dx and does not
claim the stronger Paper721ActualWholeAliasedBank1753.

Fix an arbitrary slope s_coord for each record cell in the actual quotient
target, and seek G (variation of the quotient map), ordinary factor
velocities, and private direction velocities W (variation of the column
representatives). Define G on fixed radial mark cells to be zero; on
record cells set G=s_coord−F0 W; on free cells unknown. Shared W=0 (fixed
marks). For each source s, receiver t the ordinary radial derivative
condition is

  A0 X + V_ordinary − A_record F_t W = −A_record s_coord.

Here A_record is the exact vector of product coefficients of the source
ordinary products in their record cells. Projected ambient interpolation
from §2 solves this because its C_l columns are exactly the ordinary
velocities and exclusive private-row changes. Assign a selected ordinary
coefficient the same sign for factor velocity, and a selected private
coefficient the NEGATIVE sign for W, so the two sides above have the stated
sign. Thus the equation really implies

   G(x_l⊗y_l) + F0(x'_l⊗y_l + x_l⊗y'_l)=0

for each ordinary label. It gives G(P_record)+F0 W=s_coord exactly.

All ordered-pair solutions are simultaneously realizable: a private
record cell belongs to a unique source B block (its column); an ordinary
label belongs likewise. Each ordinary B velocity coordinate belongs to
one receiving B block, independent across receivers; A velocity only to
same block. Each private dy coordinate belongs to a unique receiver
block; private dx only affects the owner mark B block. The fixed mark
radial direction omitted in a private dx is killed by F0. Hence no
contradictory reuse of physical parameters across pairs. Sum coefficients
for repeated allowed direction labels if present. This solves the exact
global linearized chart at the common actual tuple, not a new generic
normal prescription.

## 4. Realize the full slope in actual rational configurations

Put ordinary factors x_l(t)=x_l+t x'_l and y_l(t)=y_l+t y'_l; fixed marks
stay fixed. All radial product columns are quadratic. Complete the radial
list to one fixed genuine coordinate complement; M(t)=M0+t M1+t² M2 is
the actual moving full frame, det M(0)≠0. Index the frame by (radial labels
⊕ complement labels); use cardinal-equivalence to ambient coordinates.
H(t)=F0 M0+t(G M0+F0 M1) is exactly ZERO on the radial columns: base zero
and derivative constraints from §3. Its complement-coordinate block at
zero is invertible (the genuine chosen quotient), so detC0≠0. Define the
actual quotient F(t)=H(t) M(t)^{-1} wherever both frame and complement
blocks are invertible. Then F(t) kills the moving actual radials, is onto,
and N(t)=F(t)^T is a true basis of their annihilator, not an arbitrary
matrix. The exact range/kernel proof is `FBActualFrameQuotient` source
candidate (explicit two-sided frame inverse and complement inverse).

Private directions vary linearly as chosen; shared stay fixed; the
column-representative matrix P(t)=P0+tP1+t²P2 is polynomial (here fixed
marks actually make P2=0). The exact adjugate numerator has the algebraic
identity

  H(t) adj M(t) P(t)
    = det M(t)·[F0 P0+t(F0 P1+G P0)] + t² C(t)

for an actual polynomial matrix C(t). To check: expand
(F0+tG)M(t)=H(t)+t² RA(t), with RA=F0M2+GM1+tGM2; similarly
(F0+tG)P(t)=S(t)+t² RP(t). Multiply the first identity by adj M(t)P(t),
using M·adj M=det M·I, and subtract. The remaining C(t) equals
 det M·RP−RA·adj M·P. See generic `FBRationalFrameRemainder` and
`FBRationalFrameCurve` source candidates. No analytic derivative oracle.

Thus each coordinate of the true record F(t)P(t) is
  base_i + t*N_i(t)/D(t),
where D=det M, N_i=D*s_coord_i+t C_i, and N_i(0)=D(0)s_coord_i. Multiply D
and N_i by the complement determinant (and any other nonzero-at-zero
chart factors), so the condition D(t)≠0 alone guarantees full frame and
true quotient. This does not change the rational value or first-order
slope. All resulting records are genuine actual raw-factor configurations
with row-specific directions. The algebraic rational-curves-density lemma
(V24-RATIONAL-CURVE-EXACT-NONVANISHING.md, FBRationalCurveDensityV4 source)
then makes every nonzero record polynomial q nonzero at some actual
configuration. At that point freeze the chosen row-specific directions;
`qrFullOwnedPoly2039` is a polynomial of ALL raw factors thereafter. This
is precisely the shared flexible all-q seed, not arbitrary raw-alias bank.

The all-q flexible property itself does not need arbitrary raw generic
q_raw conditions at the fixed coordinate marks: the existing strong-profile
`paper_same_raw_record_full_profile_and_mixed_gains` has arbitrary B
(polynomial row matrix) and an initial actual v,N0 nonzero q, and returns
the same B nonzero at raw full profile and raw true mixed gains. Similarly
the abstract weak B2 receiver consumes any all-q polynomial row seed with
uniform owner annihilation. No illicit restriction of raw genericity to
fixed marks occurs when using these actual existing theorems.

## 5. Remaining exact formal adapters (do not conflate with proof closure)

- Pair fixed proof custody, generic common-open/rational frame/quotient
  helper strict and K checks, and actual dependent-index block assembly
  still necessary. Pair02/04 already accepted; other 17 generated only.
- Shared FA `QROriginalWeakRows2039` source builds all-q weak row P seed
  from flexible bank, via two Unit arm rows and shared literal row; source
  until actual selected imports/check. Calls the original B2 all-q count.
- Strong50 actual raw `paper_same_raw_record_full_profile_and_mixed_gains`
  accepts arbitrary B as above. `paper724_one_paired_minor_source...1703`
  is raw-pair-only (no native bank) and supplies exact actual 2h mixed
  probe rank. Flexible private row images belong to actual N^T times
  owner arm matrix (verified generic FBOwnerRowsInImagesV3). Shared
  offdiagonal row unchanged, hence its evaluation must coincide with
  actual true mixed probes after using the raw F/N coefficient identities.
- `high_exactly_shared_roster2227` supplies literal private/forward/reverse
  tags and private owner uniqueness; by index injection this is uniqueness
  of the private global cell. Generic `FBRoutedJointInjectiveV3` proves
  unique private routing kills all private coefficients, then injectivity
  of actual owner's shared-only probe yields joint injectivity. Match
  the exact `highJointBlockPoly2227` DEF and `high_mixed_cell_probe2227`
  DEF before using; no inferred alias equality. Verified generic owner sum
  annihilation and owner images are available. Exact rank-to-injectivity
  bridge for true 2h probe and all count premises still to be checked.
- Strong49/50 and small-w cycle704 wrappers must be replaced at their
  exact bank-consuming theorem interfaces with literal same numerical
  conclusions; then reuse Root988.cuts985 arithmetic and V24Six1132
  literal row membership. Do not change official Box193 or assume a
  stronger native common-dx bank.
