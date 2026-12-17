# Odd four rows: two opposite genuine tests on the same paired stratum

Fixed odd-four.md, 58927f725f961e631b70391e5c009c50cb93fe14,
imbalance delta=k ell-m d>0. Conventions: R=2m+1, n=m+1,
D=m-b, d=D+2, k=b-D-1, ell=c-n. Use its exact numerical
inequalities, the paired-root/tail certificate ODD-FOUR-TAIL.ja.md,
and the ordinary even-paper polynomial-bin rank. This checks
the two actual-stratum handoffs, not new finite certificates.

## 1. Literal order-zero space and valid dependency rows

Fix a splitting B=B0+sum_s C b_s with dim B0=b-delta and m-delta
regular G labels. At distinct regular first factors (1,t_i),
designate delta twins i_s; each gets a partner j_s with the
same first factor and middle vector b_s. Fix the companion
splitting A=G+H. The regular middle list spans B0 after deleting
any one item on a nonempty open since (m-delta)-1>=b-delta.
Both complete third lists within G and H are independent
on a nonempty open since n<c.

For an order-zero annihilator the C-arms say each value of F_G
and F_H lies in the dual radial quotients. At a G label,
subtracting its B-arm in direction y_j from the C-arm at j
in direction z_i forces vanishing on y_j for every j whose
first factor differs. The own A-arm handles its own middle
vector. For a partner this includes all b_s axes and spans B0
using regular labels other than its own twin. For a regular
non-twin it spans all B. At a designated regular twin i_s
only the b_s axis is absent: the surviving value F_G(z_i_s)
is a multiple of the bilinear form alpha_s supported on that
axis and annihilating the twin first factor. Thus F_G has
(k+1)(ell+1)+delta unknowns, F_H has k ell unknowns.
The ordinary opposite two A-arm tests per label are imposed in
the corresponding opposite matrix. This derives the extra
G coordinates from literal arms, not an enlarged arbitrary domain.

At a regular G evaluation use w in the kernel of just the
regular middle matrix. The order-zero dependency is the sum,
over other regular labels, of the C-minus-B differences with
coefficient w_j/(t_j-t_i), plus w_i times the A-arm in the
second G direction. This is identically zero on **all** forms
at order zero. Differentiate to obtain the usual opposite H
divided-difference coefficient. At a partner use the same
kernel with w_i_s=0; the exclusion makes the denominator legal.
The identity is again zero on all forms at order zero. The
two cross differences at a collision have first derivative
equal, up to sign, to the velocity difference on the other
middle factor. Thus twin, partner and other regular tests
respectively count d+1,d,d; the total is md+delta.
The H-to-G rows all use the ordinary even construction; no
division by the perturbation parameter is made on a row that
fails to vanish identically at order zero.

## 2. Realization of the tested H polynomials and tail

Its receiving H quotient is free on a dense open by the
explicit companion pencil of EVEN_FOUR §2 (use n=2b-k labels).
One may prove its nonzero minor first with free projections
P_1,P_2:B->K_H^*, then intersect the companion-pencil open.
Its third quotient has free projected G third factors. A
chosen polynomial-module test need not give independent
unprojected third factors at the witness: both desired
nonvanishing and third-list independence are open in the raw
parameters. For the actual regular G labels use the monic
basis on M=m-delta distinct slopes and D omitted markers.
The retained count b-delta is exactly dim B0, and none of
the middle b_s coordinates is used in the ordinary extraction.
Two bins of widths N*,N** are assigned to the two A-arms.
Since total width <=b and D>=delta, there are at least
N*+N** initial retained positions after assigning N_j-1
to each derivative bin. Markers w_aj extract the omitted
coordinates and have all entries nonzero:
w_(a,i)=t_i^(M-1-a)/H0'(t_i), from the expansion of
H0(T)/(T-t_i) in the monic basis.

For regular velocity t_i^u h_1-1/(t_i-A) h_2, take
u=q+2 if at least one derivative bin has width q+2, put a
maximal one first; otherwise u=q+1. The marker window has
u-1 retained powers just before the marker, with only
earlier blocks possibly intruding (not the initial block).
For fixed A, multiplying the completed divided difference
by 1-t_i/A gives the regular polynomial contribution
(1-T/A) times its window monomials and the constant
-P_2 U_j(A)/A, where U_j=sum_s w_(a_j,s)y_s/(t_s-A).
The diagonal completion is a genuine ordinary A-arm operation
and has this sign since the secant of -1/(t-A) is the positive
reciprocal product. At u=q+2 the widest block gives monomials
0,...,q, and a shorter block 1,...,q; at u=q+1 all blocks
give 0,...,q-1. Adjoining the constant basis gives the full
desired polynomial limit as A goes to infinity (for widest
blocks it is already a basis at finite A). Use decreasing
epsilon powers for the derivative blocks and divide each
respective row by its power. For P_2 fix initial positions
for the second ordinary polynomial and use only each last
retained derivative position for the constants. The moment
identity gives U_j=-A^-2 e_(a_j-1)+O(A^-3), so after
multiplying the constant system by A^3 its coefficient
matrix is I+O(A^-1). The intrusion from initial exponents
is O(A^-1) in this same scaled system. Solve simultaneously:
after epsilon to zero, those chosen P_2 images are O(A^-1)
and vanish at A infinity. For fixed A the constants have
exactly their prescribed epsilon powers, even though the
P_2 coefficient positions are not independent in the marker
rows. The first ordinary polynomial comes from the initial
P_1 positions, unaffected by the velocity-row scaling.

At a partner take x'_j_s=x'_i_s+eta h_2. For fixed A,epsilon
first divide the collision rows by eta and take eta to zero
so the D-1 restricted partner rows are completed regular
rows with no diagonal contribution (their twin coordinate is
zero). In the chosen epsilon scaling, replace marker j>1 by
marker j minus w_(a_j,i_s)/w_(a_1,i_s) times marker 1 before
normalizing. Its correction vanishes because marker 1 has
the strictly larger exponent. The same row multiplier
1-t_i_s/A is used for both. The partner gets the second
ordinary row from its collision, and P_1 b_s is chosen to
be the missing first marker polynomial evaluated at the
twin slope. Choose P_2 b_s=P_1 y_i_s+rho e_last: after
rho tends to zero the partner obtains the missing first
ordinary row, and at the twin subtract that first ordinary
from its collision row and divide by rho to obtain the
additional e_last test exactly. For nonzero parameters all
operations are combinations of actual rows. Taking the
limits in the above order gives the tested polynomial module
at all m slopes with doubled third tests at paired values,
and exactly the extra delta tail tests established separately.
The nonzero minor therefore certifies the H direction on the
paired stratum, not only in independent abstract test data.

## 3. Opposite G minor with the same pairing type

Put K=k+1, L=ell+1, d'=d+1 and a0=ceil(n/L), with
n d'>=K L+delta and K-a0>=d'-1 as in the fixed arithmetic.
Initially take free P_1,P_2:B->C^K with rank P_2=a0.
For the K L ordinary unknowns the even-paper bin witness
still applies with b=K+(d'-2)-1. In the nonbalanced case
reserve two complete bins (the first for P_2) of widths at
least two. To check existence, with A=ceil(KL/d') one has
A>L if K>d'; also 2A<=KL, since d'>=4 and KL>=4.
The first width is <=ceil(n/L)=a0. The sum of widths is at
most K+d'-1, leaving initial exponent width at least the
sum of the reserved widths minus two, hence at least their
maximum. In the balanced case, use the disjoint whole columns
as in EVEN_FOUR (each bin width <=a0, total K). No rank
constraint on P_2 is lost: the ordinary bin construction has
rank at most a0 for P_2, and its minor remains nonzero after
a small perturbation within matrices of rank at most a0
to rank exactly a0.

On the irreducible rank-a0 open parameter family the n P_2
ordinary output rows are also independent: n<=a0 L, and for
this individual test use distinct middle/third coordinate
pairs, then perturb the otherwise unrestricted H middle matrix
to full rank. Moreover the other d'-1 middle covectors at
each label are independent modulo im P_2 on a nonempty open:
one may pair d'-2 disjoint pairs of other labels on equal
coordinate axes and use different axes elsewhere. For that
label the w-kernel basis is difference on those pairs; the
divided differences of T^u (u>=2) differ generically on the
two members, so each pair gives its coordinate axis distinct
from the ordinary middle axis. Project P_1 freely (K-a0>=d'-1).
These separate per-label opens intersect the ordinary-minor
and P_2-row opens; no special pair witness is forced on other
labels.

Let N=ann(im P_2). For each alpha in N and an arbitrary
list of scalar coefficients c_i on the H third labels, one
candidate extra column has entries c_i times the evaluations
of the true middle tests at alpha. Their span contains the
whole coordinate subspace off the ordinary P_2 rows by the
per-label independence modulo im P_2. Its image exhausts
the cokernel of the first K L columns: the ordinary P_2
row projection of those columns is onto. Thus choose delta
such columns giving independent classes, since that cokernel
has dimension >=delta. Independence of the delta alpha_s
themselves is another nonempty open, since dim N>=delta.
The extra coefficients c_i are exactly coordinates on the
fixed twin third vectors of G; projected third coordinates
and these coordinates can be prescribed together and
independently for each H third vector.

Require (alpha_s P_1)_s onto on ker P_2, another nonempty
open in the joint parameters since b-a0>=delta. Define B0
as their joint kernel, choose b_j in ker P_2 with
alpha_s P_1 b_j=delta_sj, and let Q=intersection ker alpha_s
in C^K. Restricting both maps to B0 lands in Q. They may
be perturbed freely as maps B0->Q before choosing regular
G labels: preserving alpha_s, the b_j conditions and the
witness minor are open (P_2 need no longer have rank a0).
The pencil on G tensor B0 now has full quotient Q on
an open and dimension m-delta kernel. The companion
pencil from EVEN_FOUR works since dim B0-dim Q=D>=1;
it gives a dense open of pencils with independent rank-one
spanning set at distinct finite parameters. The pencil at
g_2 is also onto on a nonempty open (and compatible since
all these conditions are nonempty on the irreducible pencil
space). First choose delta<=D independent products in
this fibre and extend by products at distinct regular
parameters away from g_2, using the spanning property and
varying each chosen parameter with fixed free coordinates.
Then move the products chosen at g_2 to distinct nearby
g_2+gamma_s g_1, solving continuously with the same pivots.
The ordinary spanning set remains independent. Alter only
P_2 b_s to -gamma_s P_1 b_s. Now the partner radials lie
in the kernel, the quotient on B0 is still Q and the P_1
images of the b_s give independent complementary directions.
Thus the complete quotient is literal. On partner axes
alpha_s(P_1 b_j)=delta_sj and alpha_s(P_2 b_j)=-gamma_j delta_sj,
so alpha_s is exactly, not just generically equivalent to,
the extra paired annihilator supported at i_s. The full
augmented-minor condition persists, even though rank P_2
may have increased. The witness is on the same pairing
type after changing the affine first-coordinate chart to
make all regular slopes finite and nonzero. If at an
intermediate witness some additional raw generic conditions
such as deleting a regular middle label fail, take their
nonempty open after the rank minor: the minor extends on the
independent radial chart with the intrinsic alpha_s; its
test does not depend on imposing that deletion condition
on the special pencil.

## 4. One common origin and the literal conclusion

The ordinary G roots plus matching distinct partners, raw
regular middle columns in B0, the split-off partner axes,
third columns and two sets of first velocities constitute one
irreducible parameter family (basis charts and products of
vector spaces). The H and G rank tests above give nonempty
opens in that *same* family: they do not require two different
types of collision or assume the witnesses coincide. Their
intersection, with the radial, spanning and third-list opens,
has no nonzero order-zero annihilator satisfying all first
derivatives. A rational conormal to the deformed tangent
matrix, after clearing denominators and dividing out a
maximal common power of the deformation parameter, would
have a nonzero constant term obeying exactly those constraints.
Thus the actual deformed Jacobian has full rank. A nonzero
literal minor has integer coefficients and total degree
<=2abc, so consecutive-grid interpolation selects a single set
of fixed integer marks independent of the target tensor.
This closes the actual-row handoff in the imbalanced odd
branch, with the pinned arithmetic and independent paired-root
tail supplied. The balanced/unpaired branches are separate.
No Lean, finite calculation or GitHub modifications.
