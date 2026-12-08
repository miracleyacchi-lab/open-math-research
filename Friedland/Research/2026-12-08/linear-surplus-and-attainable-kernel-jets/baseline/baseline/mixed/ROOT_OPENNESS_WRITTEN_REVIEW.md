# Independent review of the written openness-transfer proof

2026-12-08 JST. Review by the mixed-map audit agent. The exact reviewed text
is preserved in sources/REVIEWED_ROOT_OPENNESS_TRANSFER.md.

**Reviewed source:** next_round/root/OPENNESS_TRANSFER.md  
**SHA256:** 3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24  
**Verdict:** PASS for the theorem as stated and its conditional actual-head
application. No substantive correction remains outstanding.

## 1. Abstract theorem

The incidence
\[
\mathcal G_d=\{(\mu,V):V\subset\ker C_\mu\}
\subset M\times\operatorname{Gr}(d,E)
\]
is closed in a fixed ambient product. Hence its projection to \(M\) is
projective and proper. Kernel dimension jumps do not change this fact.

For a fixed actual head, admissibility, its radial chart and the augmented
maximal-minor condition are open. The fixed-column condition
\(\dim W=D\) is essential and is stated explicitly: rank \(D\) of the
homogeneous block remains its full column rank. Therefore rank \(D+d\)
of the augmented block means exactly \(d\) independent conditions modulo
the homogeneous image.

The fiber at the special tuple is projective. Finitely many actual-head
opens cover it, and all corresponding chart/admissibility neighborhoods
contain the special tuple. The complement of their union is closed over
that neighborhood. Its proper image is closed and omits the special tuple,
so its complement gives the required open of unrestricted mixed tuples.
The fixed list of heads works for every residual plane at every tuple
in this open, although different planes may select different heads.

The amended proof treats \(d=0,\ldots,\gamma\). Since
\(\operatorname{Gr}(0,E)\) is a point, its good condition is simply
existence of an admissible head. This correctly handles the abstract edge
case \(K_{\mu_0}=0\). The preceding reviewed version omitted this harmless
zero-plane bookkeeping; its SHA256 was
cdf84d0f65fde6a24b59baa18a3085ea3ece904c9870adeebda211ac38a2049a.
That previous version is also retained unchanged as
sources/REVIEWED_ROOT_OPENNESS_TRANSFER_V1.md. No issue existed for the
intended application with \(\dim K_{\mu_0}\ge\gamma\).

I independently opened the two primary references cited in the proof:
[Stacks Project 01WC](https://stacks.math.columbia.edu/tag/01WC) states
that a locally projective morphism is proper, and
[Stacks Project 01W0](https://stacks.math.columbia.edu/tag/01W0) defines
properness to include universal closedness and records preservation under
base change. These are exactly the properties needed here. No additional
semicontinuity assertion about a varying kernel bundle is being assumed.

## 2. Actual width-two matrices

I compared the raw construction with the pinned
EXTENDED_CORE_BORDER_AND_SCHUR.md, Sections 2, 3, 5 and 6, Git blob
4de8cff192e6416b8e4f0ffe8ad3154809bb13c4.

After the own long arms of a pure head are imposed, each first slice has
\(2h+1\) strip/corner unknowns. Thus the raw homogeneous strip has the
fixed number of columns
\[
D_0=a(2h+1).
\]
There are \(a(a-1)\) radial rows and \(4k\) mixed-head rows. With
\(\nu=2h-a+2\) and \(\gamma=4k-a\nu\), the exact row identity is
\[
a(a-1)+4k=D_0+\gamma.
\]
Consequently the raw formulation already has the required full-column-rank
meaning, independently of any rank observed at the star tuple.

The radial coefficients depend only on the pure first basis, head lines
and core tails of that fixed head. They do not depend on the mixed core
tuple. On a fixed nonzero radial minor, elimination leaves exactly
\(a\nu\) columns. The mixed forcing entries include both
\(F_i(Y_i,z)\) and \(F_i(y,Z_i)\) from the literal equations. They are
linear in the core form and regular in the mixed tuple. Therefore changing
the mixed long factors away from the star does not silently remove or alter
an equation needed by the proof.

The selected heads remain admissible near the special tuple because their
actual factor conditions and fixed radial pivots are nonvanishing
conditions. There is no extra closed compatibility requirement tying a
head to the star support. A pure first basis is part of the head data and
may be fixed while the mixed coordinates vary.

## 3. Expected core rank

The source's direct proof under
\[
k\le a,\qquad k-1\le(h-1)^2
\]
is valid, including \(k=a\). Normalize the independent first factors to
the first \(k\) basis vectors. Each inactive slice contributes \(k\)
independent radial products. Each active slice has the own matrix tangent
of dimension \(2h-1\), and the other \(k-1\) products are independent in
its \((h-1)^2\)-dimensional quotient. The latter nonempty opens coexist:
each is a nonzero-minor condition in the same irreducible pair parameter
space. Thus the tangent rank is
\[
(a-k)k+k(2h-1+k-1)=k(a+2h-2).
\]
This proves the expected core-rank open, which intersects the detector open
by irreducibility. Independence of the long factors individually is not
assumed or needed.

The star-core excess \(a(k-1)\) is therefore an avoidable loss of the
special core, once the universal detector premise has been proved. The
transfer does not increase the rank supplied by that premise.

## 4. Stacking and reconstruction

For a current residual subspace \(S\subset K_\mu\), choose a
\(\min(\gamma,\dim S)\)-plane and an actual head that is injective on it.
The head has exactly \(\gamma\) residual rows, so the kernel dimension drops
by exactly \(\min(\gamma,\dim S)\). Iteration gives
\[
[Z-q\gamma]_+.
\]

Although particular heads chosen in this argument might have unsuitable
cross-head commutators, they exhibit a nonzero stack minor on the full
irreducible actual-factor parameter space. The independently nonempty
cross-head reconstruction opens intersect that stack open. The pinned
equations show that nonzero tails change only the cross-head right-hand
sides, not the commutator coefficient matrices. Mixed head rows involve
one head and one core direction, so no cross-head unknown reenters them.

Direct expansion confirms
\[
\gamma q-Z
=(aq+k)\bigl(a+2(h+2q)-2\bigr)-a(h+2q)^2.
\]
The source correctly conditions its critical-rank conclusion on
\(aq+k\) actually equalling the required ceiling. It does not assume this
arithmetic condition for arbitrary \(q,k\).

## 5. Detector premise and scope

The pinned efficient-star source, Section 6.3, explicitly states that its
Borel argument eliminates the bad locus in the entire
\(\operatorname{Gr}(\gamma,K_{\mu_0})\); the fully unused sector is used
only to classify fixed points. Therefore the old full-surplus detector
theorem, in its own stated range, supplies the premise used here.

For the newer maximal-star family, the separate geometry proof must be
used for any stronger full-\(\gamma\) claim. The old maximal-reserve
theorem with rank \(\rho<\gamma\) cannot be upgraded by openness alone;
the written transfer proof states that distinction correctly. I separately
reviewed the new full-star proof in FULL_GAMMA_GEOMETRY_REVIEW.md.

This review verifies the written abstract transfer, its raw actual-matrix
realization, the expected-core rank calculation, and the stacking bridge.
It is a mathematical review, not proof-assistant verification. It does not
independently certify the arithmetic coverage ranges developed elsewhere.
