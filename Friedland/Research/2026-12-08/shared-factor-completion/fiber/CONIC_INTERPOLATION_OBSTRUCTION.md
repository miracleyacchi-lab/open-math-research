# Exact shared-factor interpolation on a conic

2026-12-08 JST. This is a proved interpolation result and an obstruction to
one proposed degeneration. It is not a proof or counterexample to the
general Friedland conjecture. No literature-priority claim is made.

## 1. Statement

Work over C. Let h >= 1, m = 2h and r = 3h. Fix r distinct scalars t_i and
put x_i = (1,t_i,t_i^2) in A = C^3. Let y_i in B = C^(2h) and z_i in
C = C^(2h) be generic, independently chosen actual factors. Let

    L = sum_i [A tensor y_i tensor z_i
             + x_i tensor B tensor z_i
             + x_i tensor y_i tensor C].

Then the FULL three-arm tangent span, allowing all three A directions,
has exact corank

    codim L = max(0, h^2 - 3h).                         (1)

Consequently no tuple of r points whose first factors lie on this fixed
smooth conic can give a full original Jacobian when h >= 4. The claim is
about the full ambient Segre tangent spaces at these points, not tangent
directions constrained to remain on the conic.

For h >= 2 the expected critical rank of format (3,2h,2h) is exactly 3h:

    ceil(12h^2 / (4h+1)) = 3h.

These even square formats are known to satisfy the generic-rank formula.
Thus the positive corank in (1) is strictly a specialization obstruction.

## 2. A dominance lemma with an explicit inverse

Write T = diag(t_1,...,t_(3h)). On nonempty open subsets the map

    Gr(2h,3h) -> Gr(h,3h),
    W -> K(W) = {v in W : Tv in W}

is birational, with inverse

    K -> K + TK.                                      (2)

Proof. The condition K direct-sum TK direct-sum T^2 K = C^(3h) is a
nonempty open condition on K. To exhibit one K, partition the coordinates
into h triples and take one vector with three entries 1 on each triple.
The determinant of [K,TK,T^2K] is a product of nonzero three-by-three
Vandermonde determinants. For such K, W = K + TK has dimension 2h. If
v = u + Tw belongs to W and Tv belongs to W, directness forces w = 0.
Hence K(W) = K. Conversely, for a W whose K(W) has dimension h and whose
Krylov sum is direct, K(W)+TK(W) is a 2h-dimensional subspace of W and
therefore equals W. These are inverse morphisms on the indicated open
sets. The Grassmannians are irreducible, proving dominance. QED.

In particular this lemma does not replace a constrained space by an
unrelated generic subspace: it gives a rational inverse realizing each K
in a nonempty open by actual original factors.

## 3. Actual linear syzygies and their evaluated images

Put Y = [y_1 ... y_r], and W_Y = im(Y^T) subset C^r. Consider

    U_Y = {u(t)=u_0+t u_1 in B^*[t] : y_i^T u(t_i)=0 for every i}.

The map u -> Y^T u_1 identifies U_Y with K(W_Y), because its defining
equation is Y^T u_0 + T Y^T u_1 = 0 and Y^T is injective. Moreover

    y_i^T u(t) = (t-t_i) (Y^T u_1)_i.                 (3)

Thus U_Y has dimension h for generic Y. Its divided evaluations in (3)
span a genuinely generic h-plane in C^r, by (2). The same holds for Z.
Since Y and Z are independent parameter lists, their two h-planes are
jointly generic. All equations still refer to the same fixed t_i and the
same actual y_i,z_i at label i.

An explicit inverse construction is useful. Given r-by-h matrices P,Q
with [P,TP,T^2P] and [Q,TQ,T^2Q] invertible, set

    Y^T = [P,TP],       Z^T = [Q,TQ].                 (4)

Then y_i=(p_i,t_i p_i), z_i=(q_i,t_i q_i), where p_i,q_i are the rows of
P,Q. A basis for both linear-syzygy modules is u(t)=(-t I_h,I_h)^T.
The divided evaluation spaces are the column spaces of P,Q, up to a
nonzero scalar sign. Formula (2) shows that (4), together with independent
GL(2h) changes of the two long-factor bases, covers a dense open of the
actual Y,Z parameter space.

## 4. Why every conormal comes from these linear syzygies

Write a dual tensor as a 2h-by-2h matrix polynomial

    H(t)=H_0+t H_1+t^2 H_2.

The two long arms say

    y_i^T H(t_i)=0,       H(t_i)z_i=0.               (5)

The first arm says that y_i^T H(t)z_i is identically zero. In particular
it supplies y_i^T H'(t_i)z_i=0.

Here is the polynomial-module argument, with its hypotheses explicit.
The module M_Y={u in C[t]^(2h): y_i^T u(t_i)=0 for all i} has a
column-reduced polynomial basis S_Y(t). For generic Y its basis degrees
are h copies of 1 and h copies of 2. One elementary justification is as
follows. For polynomials of degree < k the evaluation constraints have
rank min(3h,2hk). A witness assigns two labels to h coordinate vectors
and one label to the other h, and uses ordinary Vandermonde evaluation;
the finitely many required rank opens intersect. Thus the filtered
dimension is [2hk-3h]_+. A basis with independent leading columns can
be constructed by successively lifting bases of the spaces of attainable
leading coefficients. Reduction of the leading term proves that these
columns freely generate M_Y. Comparing the filtered dimension determines
their degrees as asserted. Their degree sum is 3h, and

    det S_Y(t) = nonzero_constant * product_i(t-t_i).

The same statements hold simultaneously for S_Z.

It follows from (5) and the derivative scalar that

    H(t) = S_Y(t) G(t) S_Z(t)^T                     (6)

for a polynomial matrix G. To check this without a formal divisibility
assumption, at t_i make constant invertible basis changes putting y_i
and z_i in the first coordinate. The first row and column of H are
divisible by t-t_i. Their common entry is divisible by (t-t_i)^2 by the
derivative scalar. Locally S_Y and S_Z each have exactly one elementary
divisor t-t_i, since their determinant roots are simple. Hence
S_Y^(-1) H S_Z^(-T) has no pole at t_i. There are no other possible finite
poles, so it is polynomial. This also proves the converse of (6).

Independent leading columns give the predictable degree formula

    deg(S_Y G S_Z^T) = max_(j,k)(d_j+e_k+deg G_jk).

The leading matrix units are independent, so cancellation cannot lower
this maximum. Since deg H <= 2 and all d_j,e_k are 1 or 2, only the
1-by-1 degree pairs may appear, with constant coefficients. Consequently

    H(t)=U(t) K V(t)^T,          K in Mat_(h,h),      (7)

where U,V are bases of the actual spaces U_Y,U_Z. This parametrization
is injective; their leading coefficient matrices have full column rank.
It describes the entire augmented kernel, not just a convenient subspace.

## 5. Exact remaining multilinear interpolation

Let p_i,q_i be the divided evaluation rows from (3). Equations (7) give

    y_i^T H(t)z_i = (t-t_i)^2 p_i^T K q_i.

The remaining full first-arm constraints are therefore exactly

    p_i^T K q_i=0,       i=1,...,3h.                 (8)

For jointly generic h-planes P,Q in C^(3h), the rank of this map is

    min(3h,h^2).                                    (9)

Proof of (9). In chosen bases its rows are p_i tensor q_i. Take distinct
pairs of coordinate vectors until min(3h,h^2) different matrix units
have been obtained, with arbitrary remaining rows. This exhibits a
nonzero minor of the required size; full column-rank conditions for P,Q
can be imposed simultaneously. The upper bound is just the source and
target dimension. The nonzero-minor condition and the Krylov conditions
in Section 2 are nonempty opens in the same irreducible parameter space,
so they intersect. Dominance in Section 3 transfers the rank assertion
to the actual shared-factor data, proving (9) without fictitious
independence. Subtracting (9) from h^2 proves (1). QED.

In the inverse chart (4), a particularly transparent conormal is

    H(t) = [[ t^2 K, -t K ],
            [ -t K,     K ]],

with K satisfying the actual equations (8).

## 6. What has failed, and what has not been proved

For h=2,3 the restricted construction is full. For h=4,5,6 its exact
coranks are 4,10,18; in general the loss grows as h(h-3). Since generic
matrix rank is the maximum rank, no exceptional Y,Z choice at these
fixed distinct nodes can improve it. Varying the distinct nodes does not
help, because the proof works for every such choice. These are conic
specialization losses even though unrestricted even-square generic
rank is known to have the predicted value.
The parameter space of labeled tuples on a fixed smooth conic, together
with their two long factors, is irreducible. The distinct-node affine
chart is dense. Vanishing of every larger Jacobian minor on this chart
therefore extends the upper rank bound to repeated nodes and points at
infinity as well; no omitted conic tuple can improve the maximum.

This does NOT show that the actual local fiber dimension at a conic
decomposition exceeds its expected value. A deficient differential gives
an oversized Zariski tangent space to the fiber, and the fiber may still
have smaller local dimension because of higher-order equations. Thus the
result blocks a full-Jacobian witness on this locus; it does not exclude
a future higher-order fiber argument.
More concretely, a chart of ordered nonzero rank-one summands has
dimension 3h(4h+1). At the general conic tuple its fiber tangent space
therefore has dimension max(3h,h^2). For h<=3 the differential is
surjective, so the fiber is smooth of local dimension 3h there. For h>=4
only the tangent-space dimension h^2 is proved; its local fiber dimension
has not been determined by this calculation.

The all-format argument does not close. The proved dominance lemma
controls the two low-degree spaces for this particular balanced conic
configuration. It does not imply balanced splitting of the general
coefficient module at the largest-factor moment curve, nor independent
images for arbitrary V_i obtained from shared rank-one factors. No
unproved extension of either assertion is used anywhere above.

## 7. Sources and relationship to prior work

- Prior repository proof:
  Friedland/Research/2026-12-05/global-polynomial-module/PROOF.md,
  Sections 1-2 and 6-7. It already proves the polynomial factorization,
  identifies the remaining actual coefficient system, and gives one
  smallest-factor-curve obstruction (3,8,10). The present contribution is
  the explicit inverse (2), its transfer to the low-degree evaluated
  factors, and the closed exact three-arm formula (1) for the full family.
  It is not another statement of the earlier unsolved degree target.
- Friedland, On the generic and typical ranks of 3-tensors,
  https://arxiv.org/abs/0805.3777 . The exact generic-rank target and its
  distinction from an arbitrary special tuple are used only for context.
- Bruzda, Friedland, Zyczkowski, Rank of a tensor and quantum entanglement,
  https://arxiv.org/html/1912.06854v4 , Section 4.4, records the known
  generic-rank family (3,n,n); the even-square specialization above is
  therefore not an unsettled original generic-rank family.
- Abo, Ottaviani, Peterson, Induction for secant varieties of Segre
  varieties, https://arxiv.org/abs/math/0607191 . Known nondefectivity and
  exceptional cases are background; none of the rank computations above
  are inferred by extrapolation from their classifications.
- Ballico, Terracini Loci of Segre Varieties, Symmetry 14(2022),2440,
  https://www.mdpi.com/2073-8994/14/11/2440 . This is relevant context for
  special tuples with dependent tangent spaces; no theorem in that
  paper is being asserted to be the specific formula (1).

verify_conic.py performs exact finite-field checks of the original full
Jacobian against (1), the actual row-product interpolation, and the
Krylov inverse. Executed h=1,...,6 at primes 1009 and 1013: all 12 checks
passed, including all proposed augmented conormal basis columns and a
fixed unrestricted-first-factor full-rank control in each case. No
rank-dependent retries were used. Its checks are validation examples,
not the proof for all h. No Lean or official checker claim is made.
