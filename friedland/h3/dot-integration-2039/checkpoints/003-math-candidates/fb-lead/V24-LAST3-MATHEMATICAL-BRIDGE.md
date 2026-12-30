# H3 FB: original V.4 last three rows, mathematical verification only

Base: 2039 user archive at commit 8fccd8dbf809e229803356871aaefe781f19d3f8,
branch research/h3-recovery-20261230.  The exact pending input at verified
official1275 is
`Box193 (box1160 done1275 (box1160 done1161 pendingFB))`,
with `pendingFB = box1127 (beyond (Charge101.unmetBox Unified93.fb))`.
This note DOES NOT prove this whole input or report three true residuals.

Original source: unpacked/source/V24.tex §7.63--7.65 and Appendix V.4
(lines 3488--3533, 12746--12900, especially lines on GF1009 generation).
Exact Lean parents H3_V24_Direct1146/src/V24Six1132.lean,
H3_V24_Direct1189/src/Tables1155.lean, Tables1156.lean, End1163.lean;
all source archives retained, no edits. Tables1156.grid316 covers only the
other 316 table rows.  Tables1155.last3 contains three exceptional rows
(a,b,E,c,r,H)=(25,25,173,125,452,28),(25,25,174,124,451,28),
(27,27,184,154,545,29). Existing integer-plan method `six_ok` does not
prove these three; the numerical scripts explicitly list them as nofit.
Neither the three-row result nor the following mathematics is a Lean
acceptance or whole FB closure.

## Exact physical local bank

For each case partition the B columns into six width-four marked blocks
and b-24 width-one unmarked blocks.  On every marked block set quotient
height H as above.  Remaining heights are the balanced quotient of
E-6H by b-24.  Consequently:
- E=173: six (4,28,1) and one (1,5,0).
- E=174: six (4,28,1) and one (1,6,0).
- E=184: six (4,29,1), two (1,3,0), one (1,4,0).
For type (n,H,s), use a*n-H-s ordinary product points and s marked
product points; the marks have pairwise distinct A coordinate rows 0..5
and distinct block-specific first B columns. Total marks=6, widths=b,
ordinary+marked points=r, quotient heights sum E.  All these are actual
product points. Each ordinary point lies wholly in its B block.

For block source (n,H,s), receiver (m,G,t), source row vectors are
x_l tensor y_l. Let A be their row matrix and A_0 its columns in
cells i>=6 and j>=s (these are neither marks nor record cells).
Let J be a row basis of the nullspace of A_0 transpose. Receiver
ordinary and fixed-mark product rows have rank am-G; let F be a
G-row basis of their right kernel.  Then
`d' = 6*n-H+s*(a-7)` is the required row dimension of J,
provided A0 is full column rank. The source and receiver full product
lists must have independent rows (including the fixed mark if present).
No generic rank of an actual product span has been assumed.

Selected receiver mark row is c'=0 for the same block and c'=1 for
different blocks (coordinate permutations among the first six A rows
make these the required representatives). For distinct blocks ordinary
coordinates are independent parameters; for a same-block test the same
literal product points are used.  For each ordinary source label l put
b_l=J[:,l]. With q_ij=(JA)[:,i*n+j], the source residual constraints are
d'*G scalar coordinates, and the available actual velocity classes are:

1. Every ordinary label l and receiver B-coordinate u:
   b_l tensor F(x_l tensor f_u), the B-velocity of that label projected
   into this receiving block. For same block only, also b_l tensor
   F(e_w tensor y_l) for every A-coordinate w, the A-velocity.
2. Every exclusive record cell (i,j), with i<6,j>=s and owner v=i;
   or s=1,i>=6,j=0 and owner v=0:
   q_ij tensor F(e_v tensor f_u) for every receiver B-coordinate u,
   and when t=1 and its mark row equals v, also
   q_ij tensor F(e_w tensor f_0) for all w!=v.
   These are actual independent first-order precomposition changes
   preserving each marked arm, not arbitrary tangent vectors. The
   shared record cells and six fixed product cells are not adjusted
   by these exclusive-column changes.

The desired record prescribes the differential G (here G denotes a
linear quotient-map variation, not quotient height) on the record
cells, and zero on fixed marks. The undetermined free-cell values
are solved by A0. Multiplying by J gives exactly the residual of
this solution step; its kernel equals the column span of A0,
since A0 has full column rank. The displayed listed classes are
precisely the available corrections to that residual. Full row-span
rank d'*G therefore realizes every desired record differential.
Each source-receiver pair uses independent B-coordinate components
of a given label's velocity, and the A velocity contributes only
to its own B block. An exclusive record-cell precomposition change
can independently assign its value in the owning arm inside each
receiver block. Thus all ordered-pair residual solutions assemble
without incompatible duplicate variables.

The resulting quotient-map variation on true ordinary products must
lie in the image of their actual two arms. Choosing physical factor
velocities with the opposite values, and keeping a complementary
basis of the quotient fixed, yields an actual differentiable family
of quotient maps with the prescribed first derivative. Fixed marks
remain fixed. A complete record derivative right inverse is therefore
a differential of the genuine parameter-and-arm-preserving chart,
not merely abstract rank. The common actual tuple is obtained by
taking the product of the finitely many nonzero polynomial conditions:
the lifted rank witnesses, independent actual radial lists, and
the fixed-marks conditions. The common free variables are all
ordinary x_l,y_l in each block; pair-specific permutations reindex
only the given marked rows. The same-block witness uses the same
literal point variables on both sides. No incompatible factor choices
are imposed across witnesses. Over C the product is a nonzero
polynomial and so has a nonzero evaluation. The record map's surjective
differential implies a local open image, hence every nonzero polynomial
nonvanishing condition on the actual record can be attained in that
chart. This is precisely the mathematical specified-mark property in
V24 §7.63--7.65. It still requires a formal Lean bridge to the exact
definition Paper721ActualWholeAliasedBank1753.

## Fixed finite-field proof and characteristic-zero lift

The verifier v24_last3.py reproduces the exact V24 deterministic generator:
p=1009, z initially 1, except sender (4,28,1) at a25 with width-one
receiver G=2..6 initially 4. Recurrence z=48271*z mod 2147483647,
entry z mod 1009. Actual first then second factor coordinates; receiver
reuse on a same-block type. No seed search. Matrix arithmetic uses
int64; dimensions <=3198 by435 and residues <1009. Matrix products in
the evaluator are bounded by <=100*1008^2, row operations by <=1008^2
plus one residue, safely inside int64. Kernel and local rows are
formed exactly; all selected basis pivots and local rank-selected
row indices are saved in v24_last3_original.json. 19 distinct
ordered-pair types: all PASS. Largest d'G 435. The original V24
math source used echelon + back-substitution instead of full rref;
both yield equivalent kernel bases and checked exact annihilation.
Our rref selects the same pivot columns. Full rank is invariant under
invertible changes of J and F bases.

For each selected J,F kernel chart, use the pivot rows/columns and
solve for the pivot coordinates by inverse of the corresponding
square minor. Those pivot minors are nonzero modulo p, hence
nonzero over Q as well (integer determinants reduced modulo p).
The resulting kernel vectors are entries in the localization of Z
inverting the nonzero pivot determinants, whose reduction modulo p
is defined. Therefore the final checked full-rank square minor of
the rational local matrix has a numerator determinant which is
nonzero modulo p and so nonzero over Q, C. This proves the mathematical
nonzero-polynomial witness for each true local pair and then the
common record bank by the preceding common-open argument.

Exact known formal rank-lift source:
Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanLowMemory/ModularLift.lean
at 8fccd8db... blob ae881bda890306973a2fff1b43df0f717c8c2133;
FQNs RectangularH3.int_det_nonzero_of_mod,
RectangularH3.int_matrix_surjective_of_mod_rightInverse,
RectangularH3.int_matrix_surjective_of_mod.
This only gives the rank lift on an INTEGER matrix, not automatically
the rational kernel-basis chart or the global marked differential.
A formal alternative can augment original rows/cells, clearing
denominators before selecting the square minor.  Need actual Lean
kernel transport and generic record derivative closure, plus exact
type/allowed three axioms/independent leanchecker. None yet executed.

## Verification evidence and limitations

Fixed source v24_last3.py SHA256
42be0dfc882680c6b7c38d3a930f876d036340599e125a31a7b704a20653f2dc.
Pivot log v24_last3_original.json SHA256
fbb98e75321760263c14ddcbe185b82a8ee16e3041beec1d52339dd483ab3858.
Run log v24_last3_original.log SHA256
edf1daaa649605ab898906e7554378f68d91ac65c987ae0e96c71d81c9a5a50a.
These independently replay original paper witnesses, not novel
mathematics and not Lean.  A proposed alternate coordinate-free
source trial on two largest cross types succeeded only with
coordinate A0 source cells and generic target, not both coordinate;
not adopted. No new upper-rank or whole-box guarantee is inferred.

Next: use the existing `Bank29.offer91` downstream assembly if its
actual matrix `wideU6PhysicalTests1201` admits a shorter direct witness
at balanced width-one q, otherwise formalize the actual width-four
ordered-pair assembly above. The former requires recovering exact
theorem/definition types, and actual test injectivity could fail;
the latter is founded on literal successful local witnesses. Then
use `V24Six1132.use319` on actual row membership, and trim only genuine
verified FB roots. Remaining FB upper/mid require separate work.
