# Independent review of the asynchronous-ray note

Date: 2026-12-07. Reviewed file: `/workspace/scratch/82fca10a0566/continuation_prime_rigidity.md`.

## Verdict

The rational full-product identities, asynchronous remainder bounds, one-coordinate update formulas, and displayed fixed-linear-form Subspace-Theorem product are correct under the explicitly restricted model. No mathematical correction to those statements is required.

The model remains conditional on a strictly nested, bounded-leaf sequence at fixed transfer `X`. Nothing reviewed establishes such a reduction for every H2 family. In particular, the note correctly does not promote its necessary nonrecurrence conditions to a complexity bound, or its failed Subspace setup to the failure of every possible Subspace argument.

The following review is algebraic and logical. It is not a new formal proof check, not a literature-wide priority audit, and not a proof of H2. The inherited nested-return theorem was separately read in full at `Erdos1052/Reports/recurrent-path-obstruction-20261204/PROOF.md` and matches the continuation's summary.

## 1. Model and limit normalization

On a pure dyadic ray, write its cumulative heights as `H_n`, with positive increments. Iterating `p_new=2^h p_old−1` gives

\[
\frac{p_n}{2^{H_n}}=b-\sum_{j\le n}2^{-H_j}.
\]

The right side has a positive limit `α`: its total subtracted sum is at most 1, while the initial ordinary prime anchor `b` exceeds 1. At any prefix,

\[
\delta=p_n-2^{H_n}\alpha
=\sum_{j>n}2^{H_n-H_j}\in(0,1].
\]

Equality with 1 forces every future increment to be 1. Such a tail would be `p_{n+t}=2^t(p_n−1)+1`; taking positive `t=ord_{p_n}(2)` makes a later larger label divisible by `p_n`. This contradicts genuine primality. Thus `0<δ<1` is justified without an unproved digit assumption.

At the selected complete-source endpoints, `C∏p_i=2^{a_*+S}+1` gives

\[
\prod_i x_i=\frac{2^{a_*}}C+\frac{2^{-S}}C.
\]

All ray heights tend to infinity, so `∏α_i=2^{a_*}/C`. The fixed constant `C` is odd and positive, and `a_*` is the baseline integer source exponent; this ensures the integrality and parity statements below. It would be useful to retain that baseline interpretation if the note is later excerpted without Section 3.

## 2. Asynchronous remainder

For an arbitrary choice of one prefix on each of the same infinite paths, the rational limit identity still gives

\[
2^{a_*+S}=C\prod_i(p_i-\delta_i).
\]

Therefore

\[
D=C\prod_i p_i-2^{a_*+S}
=C\left(\prod_i p_i-\prod_i(p_i-\delta_i)\right).
\]

It is a positive odd integer. Coordinatewise monotonicity, using `0<δ_i<1`, proves

\[
0<D<C\left(\prod_i p_i-\prod_i(p_i-1)\right).
\]

Every prime dividing `C∏p_i` is odd and hence cannot divide `2^{a_*+S}`. This proves `gcd(D,C∏p_i)=1` exactly as claimed. It does not imply a uniform upper bound on `D`.

If only the `i`th ray changes by `p_i'=2^h p_i−1`, direct expansion gives

\[
D'=2^hD-C\prod_{k\ne i}p_k.
\]

For two rays the missing factor is literally the other moving prime; it cannot be replaced by a fixed constant. The upper bound becomes `C(p+q−1)`. Source endpoints have `D=1`; intermediate asynchronous prefixes need not have `D=1`. These distinctions are all correctly stated in the reviewed note.

The one-ray inverse rule is also correct: `D'+C=2^hD` with `D` odd, so `h=v_2(D'+C)` and `D` is its odd part. Together with `0<D<C`, this is a finite state statement. In two rays the inverse uses `D'+Cq`; the current value of `q` is an additional unbounded datum.

## 3. Rational full product and proper-subset limits

For any nonempty proper set of rays `I`, every ratio `x_i/α_i` is greater than 1. Since the product of all those ratios at an endpoint equals `1+2^{-a_*-S}`, the proper-subset ratio is at most the same quantity. Hence

\[
0<x_I-\alpha_I\le\alpha_I2^{-a_*-S}.
\]

Because all `p_i` are odd, the reduced denominator of `x_I` is exactly `2^{H_I}`, with `H_I=∑_{i∈I}H_i`.

If `α_I=u/v` were rational, clearing denominators yields a positive integer bounded by

\[
v\alpha_I2^{-a_*}2^{H_I-S},
\]

which tends to zero as the complementary heights diverge. Thus the elementary irrationality conclusion is sound. The transcendence conclusion is explicitly attributed to the inherited Ridout argument and is not reproved here. That argument's smaller-height choice is consistent: if one proper product is algebraic, its complementary product is algebraic as well because the full product is rational; one of the two denominator heights is at most `S/2` on an infinite subsequence.

A rational product of transcendental factors is possible. The reviewed note correctly identifies this as a failure of the proposed inference, not as a contradiction.

## 4. The displayed Subspace-Theorem calculation

For

\[
z=(2^{H+K},p2^K,pq),
\]

the vector is primitive: its first coordinate is a power of 2 and its last coordinate is odd. Its height is comparable to `2^{H+K}`. At source endpoints,

\[
Cz_3-2^{a_*}z_1=1.
\]

Using this form and the two coordinate forms `z_1,z_2` at infinity gives a product comparable to `2^{2H+2K}`. Using the coordinate forms at 2 gives the exact factor

\[
|z_1z_2z_3|_2=2^{-(H+2K)}.
\]

Their product is comparable to `2^H`, as the note states. It fails the required negative-power smallness. In the usual primitive-integer normalization, the raw product must be smaller than a negative power of the height; inserting the normalizing powers of the height does not rescue this calculation.

## 5. Optional strengthening for this same vector and the same two places

The preceding calculation admits a slightly stronger, still restricted statement. It is not necessary to correct the note, but it closes the possibility that a different fixed rational basis of forms at the same two places rescues this exact vector.

**Claim.** Assume the two-ray endpoint model and the elementary irrationality of `α=lim p/2^H` proved above. For any fixed triple of linearly independent rational linear forms at infinity and any fixed triple of linearly independent rational linear forms at 2, there is a positive constant depending on those forms and the fixed model such that, at all sufficiently large endpoints,

\[
\prod_{j=1}^3|L_{\infty,j}(z)|
\prod_{j=1}^3|L_{2,j}(z)|_2\ \ge c\,2^H.             \tag{*}
\]

Here both `H` and `K` tend to infinity. The claim keeps the same three coordinates and exactly the places `{∞,2}`. It makes no assertion about adding places, changing the vector, using a nonlinear embedding, or producing another independent approximation.

**Archimedean proof.** Put `A=αβ=2^{a_*}/C`. A fixed rational form `L=u z_1+v z_2+w z_3` has

\[
2^{-(H+K)}L(z)\longrightarrow u+v\alpha+wA.
\]

If this limit is zero and `v≠0`, then `α` is rational, a contradiction. Thus the only forms with zero leading limit are the one-dimensional space `v=0`, `u+wA=0`, namely the span of the source form. At source endpoints any nonzero form in that space is a fixed nonzero constant, since `z_3-Az_1=1/C`. Among three independent forms at most one lies in this space. Their absolute-value product is therefore bounded below by a positive constant times `2^{2H+2K}`. If none lies in the space, the stronger exponent `3H+3K` holds.

**Dyadic proof.** Write another fixed rational form as `L=u z_1+v z_2+w z_3`. Since `p,q` are odd, sufficiently large `H,K` give exactly these cases:

\[
v_2(L(z))=
\begin{cases}
v_2(w),&w\ne0,\\
K+v_2(v),&w=0,\ v\ne0,\\
H+K+v_2(u),&w=v=0.
\end{cases}
\]

These equalities follow from the uniquely lowest valuation term once the heights exceed the fixed coefficient valuations. Independence permits at most one form of the last type and forces at least one form of the first type. The sum of the three valuations is therefore at most `H+2K+O(1)`. Their dyadic absolute-value product is bounded below by a positive constant times `2^{-(H+2K)}`. Multiplying with the preceding archimedean lower bound proves (*).

The argument needs only irrationality of `α` for rational coefficients; the inherited stronger transcendence conclusion is more than necessary. Section 5 of the main note supplies the elementary irrationality proof.

## 6. Scope of the remaining statements

The nested modular-return summary agrees with the inherited proof: unique ordinary supply makes every path multiplier invertible modulo the starting prime; nested copies of prefixes then force a return to residue zero. The conclusion rules out recurrence and implies unbounded factor-complexity surplus along an infinite actual path. It does not bound the complexity of all source forests.

For the two-ray extension-digit relation, if both cluster coordinates were algebraic, substituting `β=A/α` produces a nonzero polynomial over the algebraic numbers satisfied by `α`. This contradicts the inherited transcendence result. Finite binary sums can nevertheless converge to nonrational limits, so no rationality follows merely from the finite-stage digit representation.

No implication in the reviewed note supplies a uniform bound on total leaf count, transfer, asynchronous defect, or context complexity. The manuscript's conclusion that H2 remains unresolved is mathematically appropriate.
