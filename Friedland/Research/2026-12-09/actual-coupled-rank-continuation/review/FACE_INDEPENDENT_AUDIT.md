# Independent audit of the moving-face relation proof

2026-12-09 JST. Audited material:
[face/PROOF.md](../face/PROOF.md), its
[verification record](../face/VERIFICATION.json), and the statement of
the retained exact pair theorem. No additional rank test was run.

## 1. Result and a display correction

The symbolic assertions in Sections 1--5 are valid with their stated
hypotheses. In the initial version, equation (9) omitted a plus sign
between dim N and rank Psi_H. This was reported to the author and
corrected in the companion proof. The mathematically correct expression is

\[
\operatorname{rank}J_\tau
=(B+h)s+\operatorname{rank}T_Y+\dim\mathcal N
 +\operatorname{rank}\Psi_H.
\]

The proof and the corank identity use this sum. No substantive defect
was found in the arguments. None of these statements supplies a
uniform surjectivity theorem for Psi_H or the required old mixed seeds.

## 2. Exact rank and the intrinsic quotient

For the block matrix in (3), pivoting im A_0 leaves the constant lower
matrix [Q,tau C_0 Z]. The rows outside im A_0 in the old component
remain zero, even if A_0 is not onto. Hence the rank identity for every
nonzero tau is exact without an old-fullness assumption. The map
kappa_f has image (Q+C_0 ker A_0)/Q in the added cokernel, so its rank
is exactly the increase. It cannot change the old deficit.

All second arms span (B+F) tensor R, with R containing both the old
and new actual radial products. Quotienting by this fixed subspace
gives exactly

\[
\{(T_Ya,\tau T_Ha):a\in\mathcal D\}+(0,\mathcal N).
\]

Its projection to the old component has image im T_Y and kernel
N+T_H(ker T_Y). This proves the corrected rank formula and the
corank identity. In particular, full span requires both T_Y and
Psi_H onto: rank Psi_H is at most delta_new and cannot compensate
for a positive delta_old.

The lift argument does not introduce independent quotient entries.
Replacing a matrix-tangent lift by one in the radial kernel changes
its derivative only inside F tensor R, which was already removed.
The dual criterion is the finite-dimensional identity
ann(ker T_Y)=im T_Y^*. Uniqueness of E when T_Y is onto, and
invariance under H -> H-phi Y, follow directly.

## 3. Generic normal form and the stationary criterion

For K<=h, generic K new second factors are independent. An element
of GL(B+h) moves their span into F, while every old second vector
still has an unrestricted decomposition y_i+f_i. Thus the indicated
map from GL(B+h) times the restricted parameter space is dominant.
Jacobian rank is invariant under this group action.

The nonempty mixed-old-full condition is a polynomial rank open
because it is equivalently the surjectivity of [J_old,N]. This
equivalence remains valid when R varies: its old radial part has
dimension Bs, and its remaining old part is im T_Y. On the common
irreducible parameter space, this open intersects the generic full
Jacobian and frozen-block rank opens. Therefore equation (13) is
valid, but is an equivalence with the target generic rank rather than
a proof of that rank. For K>h the generic new second-factor span is
larger than F, so this dominance argument does not apply.

For moving set I, projecting ker T_Y onto its moving coordinates
gives exactly (14). If the stationary mixed subsystem is onto, that
projection is onto, and equation (15) follows. Its hypothesis includes
second arms at all radial products, including the new ones; it does
not require the stationary full points alone to span.

When h=2, equation (15) is the actual pair system with K+m full
labels and r-m external first arms. In the stated range
2<=K+m<=A, the retained pair formula is

\[
[2AC-(K+m)(A+C)-2(r-m)]_+
=[2(AC-r-K)-(K+m)(A+C-2)]_+.
\]

The stationary and pair minors use the same factors and meet on a
nonempty open when the stationary hypothesis is nonempty. That
nonemptiness is correctly retained as an assumption.

## 4. Capacity obstruction at perfect targets

Assuming the r+K radial products independent, U has dimension
H=AC-r-K. The stationary spanning condition implies

\[
mL\le rL-BH=\sigma+KB.
\]

The new-group quotient has delta_new>=hH-KL and an onto moving
image needs delta_new<=mL. Direct expansion gives

\[
hH-KL=\sigma+KB-\sigma'.
\]

For a perfect target sigma'=0, the inequalities force
mL=sigma+KB, including the divisibility requirement. The numerical
budget evaluations for the three retained examples are correct.
This is an obstruction to the stationary sufficient shortcut, not
to the coupled relation map.

## 5. Relations within the new group and the infinite family

For pure-F new points, the new tangent span decomposes into the
old-second part of dimension B min(K,AC) and the added local part
of generic dimension g_h. Their two maximal-rank opens meet on the
same actual parameter space. Bounding the r old tangent dimensions
then proves (21). For K<=AC, full span requires sigma'>=Delta_h.
This conclusion is unaffected by motions of the old points, since
the lost dimensions are relations within the new group itself.

For h=1 and K<=min(A,C), the matrix-tangent sum is
A tensor Z + X tensor C with dim X=dim Z=K. Its dimension is
AK+CK-K^2, so Delta_1=K(K-1). No Segre nondefectivity assumption
is used.

For the stated family (a,2a-1,3a), a>=6, the expected target rank
is exactly a^2 and the target is perfect. The old expected count
and new count obey

\[
\left\lceil\frac{3a^2(2a-2)}{6a-4}\right\rceil
=a^2-\left\lfloor\frac{a^2}{3a-2}\right\rfloor,
\qquad 2\le K=\left\lfloor\frac{a^2}{3a-2}\right\rfloor<a.
\]

The ordered critical-range inequality is also valid. Thus the
K(K-1) corank obstruction applies to every such pure-line placement
at the optimal point budget, independently of an old seed. It is
not a counterexample to the tensor conjecture.

For h=2, the three cases of (24) agree with the retained pair
conormal theorem at E=0, including its K=0,1 and boundary cases.
In the middle range subtraction gives Delta_2=K(K-A); for K<=A
it is zero. Accordingly the pure-line obstruction cannot be used
in that useful two-dimensional range.

## 6. Recorded finite checks

The JSON reports PASS, the same integer factors at primes 1009 and
1013, no rank-dependent retries, and 52 new rank calculations.
The count is consistent with 6 radial-product ranks, 18 stationary
ranks, 18 local promoted ranks, and 10 new-group ranks. The 18 old
full Jacobian ranks were reused, not rerun.

The records distinguish the failed stationary conditions at two
moved labels in (6,8,6) and (4,4,4) from the successful coupled
full Jacobians. Agreement of their local promoted coranks does not
make the stationary criterion applicable. The (5,6,5) stationary
records and the displayed new-group redundancies agree with the
symbolic formulas. These finite controls do not establish a
uniform completion theorem.
