# Saturated relation spaces and a sharper actual paired incidence theorem

2026-12-08 JST. All vector spaces are over C and all pairings are algebraic
bilinear. This paper argument continues the frozen
`ci-stability-and-universal-detectors/nu3/FULL_PAIRED_NU3_CAP.md` without
changing it. The geometric result is not Lean verified.

## 1. Conclusions and scope

Put `a=2s+1>=257`, `rho=s-1`, `L=s+1`, and let gamma be positive with
`gamma=a (mod 4)`. Choose epsilon in {0,4} so that

    n=a-epsilon, u=(3n+gamma)/8

are integers. Use the same actual paired mixed tuple as in the frozen
proof: u independent first rows used at both special diagonal long pairs,
plus one perfect four-slice/three-mark block if epsilon is four.

**Theorem 1, large projections.** Suppose

    rho-1 <= gamma, 45 gamma <= 29a-464.                           (1)

Every reserved lower-ideal plane, with zero, one, or two long-special
stripe cells of the frozen type, of total dimension gamma and reserved
long projection size at least rho-1 has an actual admissible head detecting
it. The first covectors of the plane lie in the common first reserve.
The witnesses can all be transported to the same paired mixed tuple.
This includes `gamma<=3a/5` for a>=257.

**Corollary 2, full universal detection.** For every odd a>=257 and every
positive `gamma=a (mod 4)` satisfying

    9 gamma <= 5a-20,                                             (2)

the full actual nu3 family universally detects every gamma-plane in the
entire core conormal, with exactly `(3a+gamma)/4` mixed points. This
improves the additive constant 128 in the frozen full theorem to 20.
It reaches the earlier component-construction cap with a full proof.
Unrestricted-core openness, expected core dimension and exact-budget
stacking follow as in the frozen theorem.

Theorem 1 goes past the common-first-reserve confinement threshold, but
it only treats the specified large-projection planes inside that reserve.
It is not by itself a full universal theorem beyond (2). Small projections
and new first-direction stripe planes beyond that threshold are separate
obligations. Nor is the coefficient 29/45 a nonexistence bound; it is a
sufficient bound produced by the remaining unsaturated relation estimates.

## 2. Frozen actual equations and inputs used

Let U be the span of the ell selected first covectors on the main n nodes.
For a long-special stripe let z<=2 be its number of special cells and
lambda_e their coefficients. For a reserved plane z=0. The eight actual
columns, before applying a mixed first row, are

    p0, Dp0, p1, Dp1,
    q0, D^2q0+b lambda_0, q1, D^2q1+b lambda_1,                    (3)

where b is the actual reserved tail of the opposite long covector times
alpha0. An absent lambda is zero. The radial equation is

    p0+D^L p1-D^3q0-D^2q1=-g_reserved(Fres)-g_special(lambda).      (4)

Both g maps use the actual interpolation remainder. All core-tail
corrections in (3) are retained. No monomial or artificial forcing
substitution is made in the large-projection proof.

The fixed sparse nodes are roots of `T^a+T-1`, so they are nonzero and
have distinct values and squares. They satisfy

    t^(2L)=t(1-t).                                                (5)

The frozen generic-reserved-basis and disjoint-support construction
supplies, simultaneously,

    g_reserved injective;
    dim U=ell, U intersect DU=U intersect D^2U=0;
    b not in U+D^2U for a stripe.                                 (6)

For a projection of j>=rho-1 cells, the exact counts give

    ell <= gamma-rho+2.                                          (7)

The same construction is valid under (1). Indeed its coordinate-deletion
requirement is `gamma-z+epsilon<=c_rho`, where
`c_rho=2rho-floor(rho/2)-1`. We have

    c_rho-(gamma+epsilon) >= (19a+551)/180 > 0,                    (8)

using `c_rho>=3a/4-13/4`, epsilon<=4 and (1). The transverse first-covector
witness `alpha_i=t^(3i)`, with alpha0=1 on the main nodes, still works:
`max(3ell-1,4)<n`. This follows from

    2[n-(3ell-1)] >= 5a-6gamma-2epsilon-19 > 0.                    (9)

For a stripe, choosing the opposite reserved polynomial C0(T)=T gives
b=t^4 at this separate witness. Its exponent is in neither U nor D^2U.
Intersect this nonempty open with the independent-response open exactly
as in the frozen proof; do not assert that the response theorem holds
with that one C0 fixed. Also `n-u>=ell`, so a generic X with rows in
U-perp can have full row rank u.

For epsilon=4, choose the four padding roots with a nonzero evaluation
minor of `1,T^2,T^3,T^4`, as in the frozen proof. All selected first
covectors vanish on this padding. Actual padding forcing is therefore
zero, and its homogeneous equations are invertible. No proof below
silently gives residual capacity to that perfect block.

## 3. A general classification of saturated polynomial relation spaces

Let A and B be any finite-dimensional complex vector spaces and write

    V=(span(1,t) tensor A) direct_sum (span(1,t^2) tensor B).

For a complex subspace S of V let `q=dim_C(t) span_C(t) S`. The standard
two-point evaluation bound is `dim_C S<=2q`.

**Saturation lemma.** If `dim_C S=2q`, then there are constant subspaces
`A0 subset A`, `B0 subset B`, with `dim A0+dim B0=q`, such that

    S=(span(1,t) tensor A0) direct_sum
      (span(1,t^2) tensor B0).                                   (10)

In particular all its rational row spaces are the same split constant
space A0 direct_sum B0. The conclusion does not hold for arbitrary
unsaturated S.

**Proof.** Choose x,y at which evaluation of S has rank q, with x,y
nonzero, `x!=y` and `x!=-y`. Denote these images by E(x),E(y). Evaluation
at x and y is an isomorphism from the entire V to `(A direct_sum B)^2`.
Its restriction from S to E(x) direct_sum E(y) is injective between
spaces of dimension 2q, hence surjective.

For v=(v_A,v_B) in E(x), choose the member of S with values v at x and
zero at y. The unique interpolation formula in V gives at a generic z

    ((z-y)/(x-y)) (v_A, ((z+y)/(x+y)) v_B).

Let T_c act by the identity on A and multiplication by c on B. Since
E(z) has dimension q and the displayed transformation is invertible
for generic z, inclusion of the transformed E(x) is equality:

    E(z)=T_((z+y)/(x+y)) E(x).

Prescribing the other two values gives similarly

    E(z)=T_((z+x)/(x+y)) E(y).

Thus `E(y)=T_((z+y)/(z+x)) E(x)` for every generic z. Two choices of z
with different nonzero ratios show that E(x) is invariant under a T_c
with c!=1. The projections to A and B are polynomials in T_c, so E(x)
splits as A0 direct_sum B0. All the T_c preserve this split space;
therefore every generic E(t) is the same A0 direct_sum B0.

Every polynomial row in S consequently lies in the right side of (10).
That space has dimension 2q, proving equality. QED.

For example the three-dimensional space spanned by
`e_A0, t e_A0, e_A1+t^2 e_B0` has rational rank two and a varying row
space. Thus the equality hypothesis is necessary for this argument.

## 4. Removing the false first-reserve parameter count in saturated strata

Return to the paired model, where A and B both have dimension two.
Let r be the rank modulo U of (3), and let S be its relation space of
dimension `k0=8-r`. The polynomial rows have exactly the form V above.
In a saturated stratum `k0=2q`, (10) applies.

For v in A0 the two actual relation vectors are

    v dot (p0,p1) in U,
    D(v dot (p0,p1)) in U.

By (6), both are zero. For v in B0 they are

    v dot (q0,q1) in U,
    D^2(v dot (q0,q1))+b(v dot lambda) in U.

By (6), `v dot lambda=0` and `v dot (q0,q1)=0`. Thus all the supposedly
free relation right sides vanish. Counting `2q ell` independent right-side
parameters in these strata was unnecessary.

The family of S of split dimensions `(q_A,q_B)` has dimension

    q_A(2-q_A)+q_B(2-q_B),

whose maximum is respectively 1,2,1 for q=1,2,3. The pointwise polynomial
rank never drops because the split row space is constant. The radial row
`w(t)=(1,t^L,-t^3,-t^2)` can belong to that split space at only:

* no nodes for q=1, because the other whole block has a nonzero component;
* at most one node for q=2: only the `(1,1)` split is relevant, and the
  B-line condition fixes the ratio t;
* at most two nodes for q=3: for split `(2,1)` the B-line condition again
  fixes t, while split `(1,2)` requires `t^L=c`, whose sparse roots satisfy
  `t(1-t)=c^2`, a nonzero quadratic equation by (5).

For fixed core coefficients, (4) therefore cuts the remaining p,q space
by one independent equation at all other nodes. Including all gamma core
coefficients, even though the lambda constraints may reduce that number,
gives these AFFINE candidate dimension bounds:

| k0,q | bound |
|---|---|
|2,1|2n+gamma+1|
|4,2|n+gamma+3|
|6,3|gamma+3|

These counts apply to the genuine stripe corrections as well as reserved
planes. Their improvement comes from the exact polynomial classification,
not from ignoring the mixed corrections.

## 5. The unique contained rank-three, five-relation stratum

The frozen independent audit classifies the exceptional stratum q=3,
k0=5 where w is in the rational row span. For clarity the short argument
is included here.

High-degree separation in the vanishing augmented minors, with L>=8,
forces both `(0,1,0,0)` and `(1,0,-t^3,-t^2)` into the row span. A rational
normal consequently has the form

    z=(t^3 p+t^2 q,0,p,q).

The complex image of `V -> C(t), f -> f dot z` has dimension at most three.
If p is nonzero, normalize by p and put v=q/p. The image contains
`1,t^2,v,t^2v,t^3+t^2v,t^4+t^3v`, hence contains the independent set
`1,t^2,t^3`. Its dimension bound makes it exactly their span. Requiring
both v and t^2v to lie in that span forces v constant, but then
`t^4+t^3v` is outside it, a contradiction. Thus p=0 and the normal is a
rational multiple of `(t^2,0,0,1)`. Dimension now forces the unique space

    S*={(c,f1,f2,-c t^2): c in C, f1 in span(1,t),
                                f2 in span(1,t^2)}.              (11)

There are no Grassmannian parameters for this stratum. Its actual
relations are

    p1,Dp1 in U;
    q0,D^2q0+b lambda_0 in U;
    p0-D^2q1-b lambda_1 in U.

Conditions (6) force `p1=q0=lambda_0=0`. The remaining p,q and lambda
variables are determined by q1 in C^n, one vector of U and at most z
lambdas. Because g_reserved is injective, (4) recovers the reserved source
uniquely from those variables. The AFFINE bound is therefore

    n+ell+z <= n+ell+2.                                           (12)

This replaces the earlier bound n+5ell+22. It does not assume that a
radial source vanishes just because its homogeneous relation is special.

## 6. The rank-one actual-column stratum

Here r=1 and k0=7. Let T be the common nonzero image line of the eight
actual columns in C^n/U. We first restrict which T can occur.

Suppose an A-pair `p,Dp` has nonzero image. Write its quotient coefficients
as `c v,d v` for a lift v of T. If c is nonzero, normalize by c. Then

    (D-d' I)v lies in U+DU                                        (13)

for some scalar d'. If c=0, then T lies in the projective image of DU,
a smaller family. Since D has distinct eigenvalues, the projective family
of possible v in (13) has dimension at most 2ell. For generic d' the
operator is invertible: the projective fiber has dimension at most
2ell-1, plus one parameter d'. At the finitely many singular d', its
kernel has dimension one, so the projective fiber has dimension at most
2ell. Passing to the quotient line T cannot increase dimension.

If instead a B-pair `q,D^2q+b lambda` has nonzero image, the same argument
uses

    (D^2-d'I)v lies in U+D^2U+C b.                                (14)

The right side has dimension 2ell+1 by (6). D^2 also has simple spectrum,
because the sparse nodes have distinct squares. The generic and singular
pencil count now bounds the family of T by 2ell+1. The c=0 case lies in
the projective image of D^2U+C b and is smaller. Thus every possible T
belongs to a finite union of families of dimension at most 2ell+1.

For a fixed T and a fixed lift on a local projective chart, each A-pair
has at most two free parameters: its two coefficients on the lift
determine p injectively, because a zero pair lies in `U intersect D^-1U`.
Likewise the pair `(q,lambda)` has at most two free parameters: a zero
coefficient pair would have q in U and D^2q+b lambda in U, so (6) forces
q=lambda=0. All four pairs therefore have at most eight parameters.
The actual radial equation and injective g_reserved determine Fres
uniquely. This proves

    projective candidate dimension <= 2ell+8,
    affine candidate dimension <= 2ell+9.                         (15)

Projectivization subtracts one from the nonzero linear pair fibers; it
is not subtracting the quotient-line scale a second time. The quotient
line is unchanged when the entire candidate is scaled. Lambda-only,
c=0 and singular-pencil cases were all included above.

## 7. The complete improved incidence table

The remaining unsaturated strata use the exact frozen sparse-root bounds.
For a k0-dimensional relation space, generic polynomial rank q satisfies
`k0<=2q`. Polynomial minor degrees are d_q=(2,4,5,6). For q<=3 with
independent radial row, the norm (5) bounds all augmented rank losses by
`3d_q+6`. This yields the frozen affine bound

    (3-q)n+gamma+k0 ell+k0(8-k0)+3d_q+6.                          (16)

For a contained q=3 case not covered by (11), or q=4, the frozen bound is

    (4-q)n+k0 ell+k0(8-k0)+d_q+z.                                (17)

As before, g_reserved injectivity is what removes an extra gamma source
count from (17). The contained q<=2 cases are impossible, as is the
contained q3/k0=6 case. Combining (16)-(17) with the new exact bounds gives:

| k0=8-r | affine bound sufficient for all its strata |
|---:|---|
|1|2n+gamma+ell+19|
|2|2n+gamma+1|
|3|n+gamma+3ell+33|
|4|n+gamma+3|
|5|max(gamma+5ell+36, n+ell+2)|
|6|max(gamma+3, 6ell+20)|
|7|2ell+9|

The stated dominance over larger-q cases follows under (1), a>=257 and
(7). For example k0=2 needs `n>=2ell+29`; k0=4 needs
`n>=4ell+34` and `gamma>=4ell+20`. Substitution of (1),(7) proves all
three. The verification script also enumerates every allowed (k0,q)
and checks every dominance inequality in its stated finite range.

Every table bound is at most `(8-k0)u`. Multiplying the respective
margins by eight and using (7), it suffices to check

    9a-9gamma-5epsilon-180,
    2(n-gamma-4),
    19a-27gamma-7epsilon-348,
    4(n-gamma-6),
    29a-45gamma-9epsilon-428, 5a-5gamma-epsilon-44,
    6(n-gamma-4), 30a-46gamma-6epsilon-328,
    11a-15gamma-3epsilon-128.                                    (18)

All are nonnegative under (1), a>=257, epsilon<=4. The weakest displayed
condition is `29a-45gamma>=464`, exactly the cap in (1); it is the
unsaturated independent q3/k0=5 estimate. For r=8 the raw affine dimension
is exactly `3n+gamma=8u`. For r=0 conditions (6), followed by injective
g_reserved, kill every nonzero candidate exactly as in the frozen proof.

Projectivization makes every surviving incidence estimate strict. A
generic X with rows in U-perp therefore has homogeneous injection and
detects the prescribed whole gamma-plane. Its full row rank u can be
imposed simultaneously. The actual first-coordinate transport uses only
ell independent reserve covectors, not gamma independent covectors, so
it is valid when the plane dimension exceeds the common first-reserve
dimension. This proves Theorem 1 for its precisely stated plane types.

## 8. Full universal corollary at the component cap

Assume (2). If gamma<=rho-2 use the inherited older full nu3 theorem and
unrestricted openness. Otherwise gamma>=rho-1 and

    45gamma <= 25a-100 <= 29a-464

because a>=257 (the last inequality already holds for a>=91). Thus all
large-projection reserved planes and long-special stripes are covered
by Theorem 1.

For small projections j<=rho-2 there are no long-special cells. The
frozen Ferrers labels give exact no-overflow monomial inputs
`D^(L+2+e_j+l) alpha_i`, with distinct projection labels. With
`B=(n-gamma)/4`, we have

    B<=gamma<=5B, gamma=B (mod 2).

The lower bound uses gamma>=rho-1. The upper bound follows from
`9gamma<=5a-20<=5n`; this includes equality when epsilon=4.
Hence gamma is a sum of B entries from {1,3,5}. Use only the corresponding
5/7/9-slice paired blocks, together with the one prescribed epsilon block.
The inherited local receiver and hierarchical-scaling proof detects the
whole plane at the same mixed-tuple orbit as Theorem 1. In particular
`n-u>=gamma`, so its first covectors can all avoid the padding and can
be chosen independent. No residual row is ascribed to the perfect padding.

The common first reserve has dimension

    delta=(5a-gamma-epsilon)/8,
    delta-gamma=(5a-9gamma-epsilon)/8 >= (20-epsilon)/8 >=2.

Thus the original fixed-plane confinement is still applicable, even at
the new upper endpoint. Also gamma<2rho+1, so the frozen Borel
classification has exactly the types just treated. It excludes a closed
invariant bad locus in the full projective Grassmannian of the core
conormal. Universal detection follows.

The same actual unrestricted-core openness theorem transfers the result
to a nonempty open; the expected-core-rank inequalities hold since
`k=(3a+gamma)/4<=a` and `k-1<=(s)^2`. This proves Corollary 2 with all
actual source terms and exactly the original mixed-point budget.

## 9. Verification, provenance and remaining limits

The source manifest fixes the frozen cap proof, its independent audit,
the scalar receivers, exact actual reduction and generic-response theorem
at the starting research commit. `verify_sharp_relations.py` checks all
new arithmetic margins, all old-stratum dominance comparisons, the
endpoint padding decomposition, and symbolic two-point interpolation.
These finite checks supplement the all-dimensional proofs in this note.

The stronger large-projection theorem does not establish universal
detection up to 29a/45. It omits the beyond-reserve first-direction stripes
and does not replace the old small-projection monomial receiver theorem
outside its proven range. Work on those obligations must use actual
common factors and the prescribed mixed tuple; separate rank samples do
not establish them. The full corollary (2), however, is complete under
its inherited geometric inputs and changes no previously frozen result.
