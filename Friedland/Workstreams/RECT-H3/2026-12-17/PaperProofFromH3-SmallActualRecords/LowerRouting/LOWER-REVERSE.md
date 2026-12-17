# LOWER: turning centered and split packet loads into actual tangent ranks

Scope: the centered, split and extra plan branches in LOWER
(9250, 146, 11 formats respectively in the pinned arithmetic log).
This paper proof is conditional only on the corresponding explicit
plan checks and standard tangent quotient pivots, not on separately
realizable substitute receiving matrices. It does not use PACKETS31
or the charged-overflow assertions. No numerical census is rerun here.

## 1. Literal quotient and the assigned rows

Use cyclic owners i with M_i independent middle vectors Y_i and
M_i third vectors Z_i. Let P_g be quotient by Y_g and Q_g by
[Z_g Z_(g-1)], with dimensions K_g and e_g respectively. At order
zero in the first perturbation the free third arms remove the own
Y_g fibres. Perturb each first factor toward its actual full
destination i+1 with slopes s_j and toward permitted other targets
with second-order velocities. At evaluation v, subtract the middle
arm at v in direction y_j from the third arm at j in direction z_v.
Divide by the first small parameter and by s_j-s_v for j!=v.
Combining with coefficients w_j and with w_v times the associated
ordinary row gives full component F_i w tensor z_v where
F_i=P_(i+1)Y_i. For w in W_i=ker F_i, it vanishes exactly. Divide
the other components by the partial parameter after eliminating the
full pivots. They are, at any permitted g,

  sum_(j!=v) w_j (V_jg-V_vg)/(s_j-s_v) P_g y_j tensor Q_g z_v.

These are the explicit FIRST_GAP §1 actual quotients. In particular
the full pivots span the incoming slots because F_i is onto; one
uses the original ordinary rows for the w_v term, not a substitute
normalized row. Own slots come from genuine middle arms. Complementary
minors of F_i imply projection of W_i to any d_i label coordinates
is invertible on a common open.

In the formula take distinct centers for the disjoint packets of each
owner and for waste, with within-packet slope difference of order eta;
all partial velocities in a packet are of order eta. Taking eta to
zero after the ordinary/full pivots erases every cross-packet term.
The free ordinary products at a receiver remain one per exterior
label, independent of the later velocity limits.

For one packet of k cores and q tails, write d=d_i, choose an
integer P>d and independent small parameters tau,rho. For core
j use slope tau^(Pq) rho^(k-j) and vector partial velocity
tau^(q+1) rho^j E_(alpha_j); for tail h use slope tau^(P(q-h))
and velocity tau^h E_(beta_h). Here E is the receiving-direction
coordinate vector and alpha_j for j>d can be arbitrary. Take tau
to zero first, then rho. At a core v, core/core divided differences
have a common tau exponent q+1-Pq, while a tail h gives exponent
h-P(q-h), strictly larger since Ph+h>q+1. After removing the
common power the core/core leading term is
-rho^(j+v-k) E_(alpha_min(j,v)). Choosing the W_i basis dual to
the d smallest other core indices removes those chosen columns from
all the other rows; every larger index has a strictly later rho
exponent. This gives exactly the core assignment, as actual pure
products, including the case q=0.

At tail h the earlier-tail r<h leading exponent is r-P(q-h),
the core exponent is h-P(q-h) and the later-tail s>h exponent is
h-P(q-s); these three ranges are strictly ordered. Take basis
vectors dual to earlier tails for the first h-1 rows. This gives
their pure products at beta_r. Then use the kernel of all these
earlier-tail coordinate functionals on W_i; it has dimension
d-h+1 and injects into the core coordinates by the complementary
minors. Its remaining rows give independent *coefficient vectors*
on the core support, all at beta_h. They are not asserted to be
independent after P_g until the receiver argument below. This
construction uses a basis of the same actual W_i at each label;
all divisions precede the corresponding nested limits and all
scaled rows are obtained from rows at nonzero parameters. There
are no independent velocity variables for separate copies of a
shared label. These checks prove exactly the token lists used by
the centered/split/extra verifiers (including multiplicities in
the core test).

## 2. Full-slot receiver witness without guard inflation

Fix one receiving owner g. Reserve every label of every packet
placed there, not just evaluations having nonzero derivative
delivery. In particular all pure support labels and the whole core
support of any combination are reserved. Put the labels of any
packet in distinct slots in the e_g-dimensional third quotient,
as prescribed by its verified slot assignment. This is possible
independently for every packet at this one receiver, since all
exterior third labels are absent from [Z_g Z_(g-1)]. Different
packets may use the same slot. Every reserved label contributes
one ordinary row, including support-only labels. If the actual
loads sum to s+D, with s reserved labels and D delivered derivatives,
add K_g e_g-s-D unused exterior ordinary labels to the spare
slots. There are enough because N_g=R-M_g-M_(g-1) and D>=K_g e_g-N_g.
Any such extra label is disjoint from every reserved support
and is used once. Each final slot has exactly K_g products.

For each slot and each exterior donor i, the coefficient vectors
in its M_i coordinates are independent *before projection*:
at most one evaluation of each packet occupies the slot; its
ordinary index and pure indices are distinct, and at a tail
the combination list on the core is independent and disjoint
from the tail indices. Different packets use disjoint coordinates
and the added ordinary indices avoid all packets. Thus no added
middle-column guard is needed if the projected matrices can
be varied also with coefficient kernels held fixed.

Here is that conditional variation with its exact order. Fix
Y_g,Y_(g-1) on the open where P_g Y_(g-1) is onto when needed;
the nonempty condition follows from M_(g-1)>=K_g. Visit the
exterior owners in reverse cyclic order g-2,g-3,...,g+1.
At current i the actual successor span has been chosen, and
P_g maps it onto the receiver quotient because
M_(i+1)>=K_g and this open was retained at the successor step.
The combined linear map on a free column
      y -> (P_(i+1)y, P_g y)
is surjective: lift the first component and correct the second
by a vector in ker P_(i+1)=span Y_(i+1). Thus first choose
F_i generic with every needed complementary minor nonzero,
then P_gY_i varies freely in that very fibre. It follows that
W_i, the tail coefficient vectors (using any nonsingular
rational normalization chart), and pure products' coefficient
indices remain fixed, while the whole projected middle matrix
is free. There is no need to assume independently chosen P_g
and P_(i+1) for overlapping owners.

For each slot separately select images of the independent local
coefficient vectors independent modulo earlier products. These
are nonempty rank opens in the same free projected matrix,
because the load is K_g and earlier lists were independent.
Their finite intersection is nonempty. The resulting tests are
also nonempty opens in raw Y_i, with F_i now allowed to vary.
Hence full middle basis rank and surjectivity of P_g on this
new chosen span, needed only when it is the next successor,
can be imposed simultaneously: they are separately nonempty
open conditions when the size inequality holds. This last
perturbation stays in the current rank open rather than assuming
full basis rank on a deficient frozen fibre. No earlier list
changes when Y_i varies, as those lists depend only on their own
and successor middle data, besides the frozen g. This closes
the induction and proves an actual receiver minor.

## 3. Common original placement and what the verifier supplies

For centered and split plans the verifier places primary,
secondary and any primary-only lists in the specified order.
For the extra records it uses donor/packet order instead.
The construction needs neither order specially: it uses the
specific injective within-packet slot choices and actual loads
certified by that order. The verifier includes the whole packet
length, even when some weights equal one, checks no slot exceeds
K_g and total derivatives cover the demand. Every relevant
M_(i+1)>=K_g follows from min M>=max K directly. Thus the
proof applies to all three verified routes, including the
two-packet record (15,62,109), not only one packet per donor.

Each receiver witness proves nonvanishing of a minor on raw
middle and third marked pairs, with quotient and kernel maps
rational on nonzero-minor charts. The individual receiver
specializations need not agree; a common configuration follows
by intersecting finitely many nonempty opens on the same
irreducible raw product of independent owner-basis charts
and free third factors. The packet colors, centers and formulas
for velocities are fixed globally, not reselected for each
receiver. The joint limit rows have one receiving block each.
Consequently in that common configuration the limiting actual
row span fills every residual block after the full pivots.
Reverse the nested slope limits, then the quotient/full-pivot
limits, preserving a nonzero minor at each step by continuity
or polynomial nonvanishing. Restoring the original pivots
gives a nonzero maximal minor of the literal R-label tangent
matrix. It has integer coefficients and total degree <=2abc,
so coordinate-by-coordinate interpolation gives marks from
{0,...,2abc}. Fix those marks before asking for a representation
of any tensor; thus the official quantifier order is preserved.

**Status:** mathematical bridge for centered, split and extra
LOWER routes. Arithmetic plan verification and the soundness
of the untouched Hall/charged/positive/divisible/reduced
route inputs are not counted as new results here. No Lean,
finite-field proof or repository writes.
