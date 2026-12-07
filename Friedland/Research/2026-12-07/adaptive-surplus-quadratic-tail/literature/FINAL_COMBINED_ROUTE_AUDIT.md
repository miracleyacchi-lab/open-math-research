# Final mathematical review of the adaptive quadratic tail

2026-12-07 JST. Independent review by `literature_audit`. This is a mathematical audit of the stated argument, not a Lean verification or an acceptance of the assigned parent.

## Verdict and reviewed versions

**Pass: no substantive mathematical error was found in the combined route.** The earlier precision requests have been incorporated: the tangent factors and nonnegative point count are defined, the monomial head slopes are explicitly a detector specialization inside the unrestricted block family, and the Vandermonde columns are ordered by their distinct weights. The final Section 6 precision update was also read: the direct opposite-parity construction starts at the first width satisfying `G(a+2n-2)>=C`. This correctly includes an integer threshold crossing without equality and leaves the proved strict bridge interval unchanged.

The following local snapshots were read together:

| File | SHA256 |
|---|---|
| `../PROOF.md` | `09d9ac4d7bc496180192b69af57bb1acef0ce9119fdf8088e859bca239a36ec4` |
| `../geometry/ARBITRARY_SURPLUS_SCALED_COPY_PROOF.md` | `1de440ab5e4609951f93b0710171de74f899c689f46f34f95fce907e93803473` |
| `../geometry/INDEPENDENT_LITERAL_STATIC_AUDIT.md` | `d648f5b7152e52c27d373617419621c4a271b4d59c7df1f8d137afbaccc953a4` |
| `../audit/QUADRATIC_BOTH_PARITY_TAIL.md` | `d3322e3c19f9974990ccf3bd5506250a0c609bbb414ab3f5e572c288577bf9e6` |
| `../sources/ASSIGNED_PARENT_CONTEXT.lean` | `93e0d7f48cf6cade05e5e7b0f1deb5df604fd31a25dabc2a75af9755299b525b` |

No additional broad parameter test or literature search was used for this final review. The exact finite controls and their source-to-equation audit are separate corroboration; the arbitrary-dimension conclusion rests on the symbolic argument.

## 1. Definitions and target quantifiers

The original tangent map has domain consisting of the three varying arms at each fixed actual rank-one factor triple. Its conormal is the annihilator in the dual tensor space, not the derivative kernel. The point count is exactly

\[
r=R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

The copied assigned parent first requires bounded integer factors x,y,z, then quantifies over arbitrary complex tensors T, and only then chooses the three varying arms. The nonzero original Jacobian minor has degree at most twice the ambient tensor dimension. Evaluation on the full product grid of size `2am^2+1` therefore supplies factors in the required finite types before T is chosen. Surjectivity then supplies the arms for every T. No Schur-denominator bound is substituted for the degree of the original Jacobian.

The generic-rank conclusion is also correctly distinguished from this universal tangent-expansion statement. Dominance gives an open set of tensors of rank at most r, while the lower secant dimension bound excludes rank at most r-1 on a nonempty open. It does not assert that every tensor has rank at most r.

## 2. Core dimension, fixed-point reduction, and simultaneous marks

The restricted mixed factors lie in fixed codimension-gamma support spaces. Under

\[
k\le a-\gamma,\qquad h\ge\gamma+1,
\qquad k-1\le(h-\gamma-1)^2,
\]

the exact-core rank condition is a nonempty open. For each label the other marked products have independent images in the corresponding quotient by its matrix tangent. These conditions can be intersected for all labels. Their intersection proves the stated Z; it does not require independent marked long-factor vectors.

The bad locus on `Gr(gamma,K)` is defined using all intrinsically admissible actual pure blocks. It is closed and projective. The product of pointwise-support stabilizer shears and triangular complement groups is smooth, connected and solvable, preserves the marks, and preserves this full block family. The fixed-point theorem is consequently applicable. A nonzero contraction on a support vector produces gamma independent shear images plus the original tensor, forcing a contradiction in a gamma-plane. The plane must lie in the unused tensor sector. Distinct torus weights and triangular invariance then give exactly the size-gamma lower ideals.

The adaptive power assignments do not change the covector bases, support spaces, mixed marks or group. They only change the actual pure tails used to test a particular ideal. The Ferrers offsets enumerate its projection by distinct integers from zero to one less than the projection size. The resulting weights `gamma*i+d` are distinct, and the explicit scaled-gadget matrix is an ordinary Vandermonde after nonzero row and column rescalings.

Every ideal detector is nonzero at the same displayed star/E mixed tuple. Freezing its own pure block gives a nonzero augmented minor in the same restricted mark parameter space. The finitely many such opens meet the exact-core open. This is a valid way to obtain one common mixed tuple. It does not assume that independently selected mixed tuples can be reused, or that row-family spanning alone gives independent simultaneous rows.

The augmented minor includes all homogeneous columns and gamma detector columns; full augmented rank implies homogeneous injectivity as well. The intrinsic formulation avoids imposing invariance on an arbitrary fixed pivot chart.

## 3. Literal gadgets and completion to the original map

The one-mode three-slice and three-mode five-slice gadgets, their nonzero homogeneous minors, left kernels, and scalar detector polynomials agree with the independent geometry derivation. The three-mode polynomial is positive for every required exponent because its largest-base term dominates the absolute sum of the others at exponent four and the normalized competing terms decrease thereafter. The one-mode polynomial is nonzero for every nonnegative exponent.

Scaling actual nodes gives exactly the four row factors stated in the proof. The inverse row factors on the left kernel yield the claimed exponent scaling. Padding uses square invertible homogeneous blocks and contributes no surplus or detector inhomogeneity. The fixed first covectors remain independent and annihilate every mixed first factor.

The degree condition is `s>=gamma+3`. The complete reserved power lists can be permuted to realize every ideal-specific assignment. The two long core-tail corrections vanish on the chosen unused test tensors, because both marked long factors annihilate the relevant covectors; they remain included in the unrestricted raw equations.

After the fixed-point argument, each residual subspace admits a block of maximal possible rank. Successive choices therefore yield the rank of an entire stack, not just the span of its possible individual rows. On the irreducible product of unrestricted block parameters the nonzero stack minor can be intersected with all cross-head commutator opens. The pinned reconstruction then gives the original full tangent map. Its elementary parameter-count lower bound agrees exactly with `[Z-gamma*q]_+`.

## 4. Critical counts and both small boundaries

Writing `C=a(a-2)^2` and `D=a+2m-2`, the candidate is exactly critical if and only if

\[
(\gamma-4)D<C\le\gamma D.
\]

The proof changes surplus at the exact ceiling transitions. It does not retain an eventually excessive fixed count. Decreasing the surplus by four preserves the available geometric hypotheses, so the direct intervals join.

For `a!=15`, the choices `G=a-4*ceil(a/5)` and `tau=G+2` satisfy the two geometric input ranges. The width-one bridge is used only before the direct opposite-parity G interval. Its strict ceiling inequality is precisely the strict inequality defining that interval. Its capacity is positive because the initial block index exceeds `s^2`.

At **a=13**, `s=6`, `G=1`, `tau=3`, `k=4`, and `Z=376`. Hence `q=ceil(376/3)=126` gives `L=258`. The opposite-parity direct index is 387; the bridge covers the intervening indices with the exact critical count. This argument does not need the earlier complete a=13 closure, although the new sufficient range overlaps that prior result.

At **a=15**, the formal substitution into the general formula would require an unavailable one-mode surplus-five core. That substitution is correctly excluded. Instead the three-mode surplus-three construction has `h=8,k=12,Z=612`, so its even tail begins at `q=204,m=416`. The one-mode surplus-one construction has `h=7,k=4,Z=627`, starting at odd width 1261. The width-one bridge from `m=8+2q` has capacity gap `q-23` and is exactly critical for `204<=q<=625`; it covers odd widths 417 through 1259. At `q=626` the direct one-mode construction supplies 1261 with the required lower count. There is no missing width at the switch.

The formula for L has leading coefficient 5/2, and the stated uniform upper bound follows from the positive cubic numerator at a>=17 together with the explicit a=13 and a=15 checks.

## 5. Claims and dependency limits

The proof supplies a uniform both-parity quadratic tail for odd first axes at least thirteen, and the exact structural conormal formula in its stated surplus ranges. It does not close every pre-tail width, the assigned parent, the general Friedland conjecture, or the geometric Lean obligations.

The prior one-parity multi-triple ranges and earlier surplus-three both-parity range remain prior work. The a=15 sufficient start is unchanged; a=13 was already covered more strongly. The literature discussion correctly avoids an exhaustive-search or global-priority assertion.

The concurrent exact-three-dimensional marked-tangent result is not an input to this proof. Its separate relationship is recorded in `CONCURRENT_RESEARCH_REVIEW.md`.

**Signed audit:** `literature_audit`, 2026-12-07 JST. All mathematical dependencies requested for this final combined review have been examined; no additional correction is required for the reviewed snapshot.
