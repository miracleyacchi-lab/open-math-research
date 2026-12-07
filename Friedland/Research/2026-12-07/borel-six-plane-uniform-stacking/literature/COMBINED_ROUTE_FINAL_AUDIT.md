# Independent mathematical audit of the combined uniform-tail argument

Reviewed by: `literature_audit`, independent mathematical review.

Date: 2026-12-07 JST.

**Verdict.** The complete mathematical route below passes review. Both exact finite gadgets and all six detector families have passed the separate independent reconstruction; the accepted input and report hashes are recorded in Section 11. The review found no remaining logical obstruction in the geometric transfer, shared-factor quantifiers, open-set intersections, expected-rank arithmetic, or bounded-integer transfer. This document does not substitute a numerical scan for the exact replay. No Lean acceptance or proof of the full Friedland conjecture is asserted.

The reviewed argument combines:

- the literal conormal and cross-head formulas in `EXTENDED_CORE_BORDER_AND_SCHUR.md`;
- `root/UNIFORM_INTERPOLATION_IDENTITY.md`;
- `geometry/UNIFORM_GADGET_PROOF.md` and its two exact JSON gadgets;
- `literature/BOREL_SIX_PLANE_REDUCTION.md`;
- the inherited width-one and odd-grid theorems, with the exact new gates in `audit/OPTIMAL_STACK_PARITY_GATES.md`.

The interpolation sign, all five functional coefficients, and the padding formulas have additionally been derived independently in `literature/INTERPOLATION_AND_BOREL_AUDIT.md`.

## 1. Parameters, spaces, and quantifier order

The two even-width families are

| First dimension | Core width `h` | Shared marks `k` | Free modes `nu` | Core conormal dimension `Z` |
|---|---:|---:|---:|---|
| `a=4u+1` | `2u` | `u+1` | `1` | `16u^3-4u^2-7u+1` |
| `a=4u+3` | `2u+2` | `3u+3` | `3` | `16u^3+20u^2+u-3` |

Here `u>=3` and `4k-a*nu=3`. Write `m=h+2q` and `r=aq+k`. The construction has `q` pure blocks with `a` points apiece, and `k` common mixed points. The mixed points are chosen once; each pure block then varies its actual factors independently. The same mixed vectors enter every block in their respective pure first bases. They are never independently replaced by their coordinates in another block.

Let `A,B,C` have dimensions `a,h,h`. Fix codimension-three supports `A0,B0,C0` and choose three independent unused covectors in each annihilator. Every shared mixed mark lies in `A0 x B0 x C0`. The final original tangent map uses these actual fixed factors, and its surjectivity means that every target tensor can be obtained by suitable arm coefficients after the factors have been fixed.

## 2. The exact core open is nonempty on these restricted supports

Both families satisfy

\[
k\le a-3,\qquad k-1\le(h-4)^2.
\tag{1}
\]

Explicitly, the second inequality is `u<=(2u-4)^2` in the first family and `3u+2<=(2u-2)^2` in the second. Both hold for every `u>=3`.

The first vectors may therefore be independent inside `A0`. For a given long-factor mark `(y_l,z_l)`, project the other marked products into

\[
(B0/\langle y_l\rangle)\otimes(C0/\langle z_l\rangle).
\]

This quotient has dimension `(h-4)^2`; product vectors span it. Hence the images of `k-1` generic product vectors are independent. This is a nonempty polynomial open for each label `l`, and the finitely many label opens intersect in the irreducible restricted-mark parameter space.

Thus the span `E` of all marked products has dimension `k`, and

\[
E\cap(B\otimes z_l+y_l\otimes C)
=\langle y_l\otimes z_l\rangle.
\]

Using the independent first marks as the first `k` first-factor basis vectors, the corresponding scalar slices have `k+2h-2` conditions, and the other slices have `k`. Therefore

\[
\dim K=a(h^2-k)-2k(h-1)=Z.
\tag{2}
\]

This proves an actual restricted nonempty open with the correct dimension. It does not assume that `k` long vectors can be independent when `k>h`, or that genericity in an unrestricted space automatically persists on a smaller support.

## 3. Specialized detector points and generic core points can coexist

At the finite gadget specialization the long marked products can be highly degenerate. This causes no difficulty because the detector tests concern fixed unused core tensors, all of which belong to `K(P)` for every restricted mark tuple `P`, whether or not its core dimension is generic.

The literal homogeneous strip system has `d=a(2h+1)` unknowns and `d+3` equations. A nonzero square augmented determinant, or an independently proved homogeneous rank followed by a nonzero reduced determinant, gives a nonempty open in the restricted mark space. The five interpolation terms and the two finite gadgets prove six such determinant conditions, with the same three unused covectors per factor.

The exact-core open from Section 2 and the six detector opens intersect. Freeze one mark tuple `P` in that intersection. Now `dim K(P)=Z` and every one of the six fixed three-planes has an actual admissible detecting block. No density of the special star/extra product configuration is required.

If separate detector witnesses begin with different marks, their minors are still nonzero polynomials on the same fixed restricted space. Freezing the corresponding pure block coordinates and intersecting their six nonempty opens gives one common `P`. In the supplied gadgets the six tests already share their actual specialized marks.

## 4. The universal bad-three-plane locus is a complete invariant variety

For this fixed `P`, use the full intrinsic open on which the literal homogeneous map `H_p` is injective. Its cokernel has dimension three, and the actual Schur map is

\[
\mathcal S_p:K(P)\longrightarrow
\mathbb C^{d+3}/\operatorname{im}H_p.
\]

For each fixed admissible block `p`, rank at most two on a three-plane is a closed condition on `Gr(3,K(P))`. It may be expressed intrinsically by the determinant of the induced map of the tautological rank-three bundle, or by the vanishing of the square augmented determinant. The locus bad for every admissible block is the intersection of these closed sets. It is closed and projective, with its reduced structure.

The pointwise stabilizer used in each factor is the semidirect product of all shears from the three-dimensional unused complement into the marked support and a triangular subgroup on that complement. Its product over the three factors is smooth, connected and solvable over the complex numbers. It fixes `P`, preserves `K(P)`, and preserves the entire actual pure-block family. Long-factor transformations extend by the identity on each head, and first-factor transformations are allowed because pure first bases are unrestricted.

The admissible open is defined by intrinsic homogeneous injectivity, so it is preserved under these transformations. Invariance would not be justified by choosing only one fixed Schur row chart; that shortcut is not used here. Transport of the actual equations makes the universal bad locus invariant.

The applicable external theorem is the Borel fixed-point theorem for a smooth connected solvable algebraic group acting on a nonempty complete variety. It is stated in J. S. Milne, *Algebraic Groups*, CUP 2022 corrected file, Corollary 17.3, printed p.353, with the standing smoothness and connectedness hypotheses immediately before the corollary:

https://www.jmilne.org/math/Books/iAG2022.pdf

## 5. The six tests exclude every fixed point

Suppose a group-invariant three-plane contains a tensor with a nonzero contraction on `A0`. The three independent unused first covectors yield three independent shear differences, all annihilating `A0`. The original tensor does not annihilate `A0`, giving four independent vectors, a contradiction. Repeating in the other two factors confines the three-plane to

\[
\operatorname{Ann}(A0)\otimes
\operatorname{Ann}(B0)\otimes
\operatorname{Ann}(C0).
\]

This reasoning uses containment of the actual marks in the supports, not equality between their spans and the supports. In particular it applies to the one-mode base, whose four first marks span only a small part of the ten-dimensional chosen `A0`.

The product diagonal torus has distinct weights on the 27 coordinate tensors. A fixed three-plane is therefore coordinate. Triangular invariance makes its index set a lower order ideal of cardinality three in the product of three chains. There are precisely six such ideals:

`{111,211,311}`, `{111,121,131}`, `{111,112,113}`, `{111,211,121}`, `{111,211,112}`, `{111,121,112}`.

The six actual detector tests exclude them all. Borel fixed point then implies that the universal bad locus is empty. Consequently every three-plane has some block whose restriction has rank three. Extending a one- or two-dimensional subspace to a three-plane gives the corresponding maximal-rank conclusion in those dimensions as well.

This proves the required statement about every residual subspace. Linear spanning of the complete row family alone would not prove it and is not the argument used here.

## 6. Successive actual blocks give optimal simultaneous rank

Start with `K(P)`. At each stage choose an actual block of rank `min(3,dim S)` on the remaining kernel `S`. Each new block lowers its dimension by exactly that amount. Thus for each finite `q` there exists a stack of actual blocks, all sharing `P`, with rank

\[
\min(3q,Z).
\tag{3}
\]

A corresponding nonzero minor gives an open in the irreducible product of the `q` pure-block parameter spaces. Rational Schur coordinates may be used locally after including their already nonzero denominator factors; equivalently one may work with literal augmented equations. A fixed arbitrary choice of independent three-row planes is never introduced.

All generic assertions here are made for each fixed finite `q`. No countable intersection of Zariski opens is needed.

## 7. Cross-head reconstruction and extension to unrestricted factors

For two distinct heads the inherited literal conormal equations form a square linear system whose coefficient determinant is a commutator determinant. Each ordered pair has a nonzero witness with distinct spectra; the first pure bases of distinct blocks are unrestricted and independent. The coefficient matrix does not involve the common mixed marks or the core tails. Tails only change the right side.

Hence each cross-head determinant is a nonzero open on the same pure-block parameter product used in Section 6. Finitely many such opens coexist with the nonzero stack minor by irreducibility. All cross-head entries are then uniquely reconstructed and impose no extra condition on the core or strips.

The complete original conormal therefore has dimension

\[
[Z-3q]_+.
\tag{4}
\]

At `q>=ceil(Z/3)` it vanishes, so the actual tangent map is surjective. This produces a genuine point of the full unrestricted factor space at which an original maximal Jacobian minor is nonzero. The same polynomial is therefore not identically zero on that unrestricted space. The restricted support family need not be dense for this transfer. This is precisely an existence-to-open argument after the complete actual witness has been obtained.

## 8. Expected ceiling, both parities, and scope

For both even-width families,

\[
(aq+k)(a+2m-2)-am^2=3q-Z,
\qquad m=h+2q.
\]

For `q>=ceil(Z/3)` this slack is nonnegative and strictly smaller than `a+2m-2`; the count is exactly

\[
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

The inherited width-one theorem applies because its budget surplus is positive throughout the new even tail. Its next-count ceiling gate is retained: for `a=4u+1`, it ends at `q=Z+4u-2`; for `a=4u+3`, it ends at `q=Z+4u+1`. In each case the last supplied odd width is exactly two below the old odd-grid onset. The direct old odd-grid construction starts at the next odd width. At that switch the width-one count would be one too large, and the argument uses the direct odd count instead.

It follows that every odd `a>=13` has the both-parity sufficient onset

\[
\boxed{
M_e(a)=2\left\lceil
\frac{a(a-2)^2-3(a-2)}{12}
\right\rceil,
\qquad
m\ge M_e(a).
}
\tag{5}
\]

The examples `a=13,15,17,19` give `258,416,630,908`. They are consequences of the symbolic argument, not the evidence for arbitrary `a`. The unbounded earlier square widths and general rectangular formats are not settled by (5).

## 9. Generic rank and the dimension lower bound

The affine cone of rank-one `a by m by m` tensors has dimension `a+2m-2`. Addition of `r` such tensors has image dimension at most `r(a+2m-2)`. Therefore fewer than `R_a(m)` terms cannot represent a general tensor in the `N=am^2` dimensional ambient space.

The surjective differential supplied above makes the rank-`r` sum parametrization dominant. Its constructible image contains a nonempty open, giving actual generic tensor rank at most `r`, not merely a statement about the closure of the image. With `r=R_a(m)`, the dimension bound gives equality.

This conclusion is over the complex numbers. No uniqueness of decompositions or conclusion about all real typical ranks is used.

## 10. Bounded integer witnesses from the original Jacobian

Choose a nonzero `N by N` minor of the original tangent Jacobian at the constructed actual point. Each Jacobian entry is a product of two factor coordinates, so this determinant is an integer polynomial of total degree at most `2N`, and in particular degree at most `2N` in each variable.

A nonzero multivariate polynomial whose degree in each variable is at most `2N` cannot vanish at every point of the product grid

\[
\{0,1,\ldots,2N\}^{\text{number of factor coordinates}}.
\]

Induction on the number of variables proves this directly from the univariate root bound. Thus there are fixed factor coordinates in this integer set at which the same minor is nonzero. These are exactly coordinates in `Fin(2N+1)` under the original convention, and they give the original universal-target surjectivity predicate.

The degree bound is applied to the original polynomial Jacobian minor, not to a numerator produced after rational Schur elimination. Clearing elimination denominators cannot invalidate or enlarge this original `2N` bound. The result proves existence of bounded integer witnesses; it does not claim to have enumerated the enormous grid or displayed a dense global witness for every format.

## 11. Accepted artifacts and consolidated-proof snapshot

The independent reconstruction reports both have `status: pass`; their recorded input hashes match the current gadget files. The verifier reconstructs the literal rational homogeneous matrix, chooses a new left kernel, and independently expands all six detector families. It does not accept the saved producer H/L/B matrices or coefficient tables as evidence.

| Artifact | SHA256 at acceptance |
|---|---|
| `geometry/nu1_uniform_gadget.json` | `af564f518b831ed3e9d82fa102a2aa853ecb69f9ca653bd9a4c392e82b8db0bd` |
| `geometry/nu3_uniform_gadget.json` | `a7c21ceafae6d6af65bb44c4076a678a927a4f98b129990fc3fa558b8152338c` |
| `audit/reconstruct_uniform_gadgets.py` | `d670364ab16d1ac27d27433e8294d64affca894f538d578f98737ed12bf734b8` |
| `audit/nu1_independent_reconstruction.json` | `91ff67ced0f9a8fc0a5ce216b328d6732ba4e0d9c693b80047cb13fbb36de563` |
| `audit/nu3_independent_reconstruction.json` | `b6c13277cff1b0e8ba11a41e184a9ad52ea1c75177f0b50f9d5483086b754923` |
| Consolidated `PROOF.md` inspected in full | `cbc3a3a904e90d5a0b579185510d3a50c44e9aea1afec58c6b6e7fb683920333` |

The one-mode report verifies all six families for every integer `s>=6`. The three-mode report verifies them for every integer `s>=7`, with permanent-dominance cutoffs 7 for AA, 14 for BB/CC/BC, and 15 for AB/AC; each required earlier exponent is exactly nonzero. These establish the finite arithmetic hypotheses used in the mathematical route. The consolidated proof at the listed snapshot has been inspected for substantive mathematical errors and agrees with this audit.

## Final review status

The shared-factor order of choices, codimension-three core rank, special-to-generic perturbation, projective bad locus, group action, six fixed-point classification, maximal-rank stacking, cross-head open intersection, unrestricted transfer, parity gates, generic-rank lower bound, and bounded-grid conclusion have all been independently checked mathematically. The explicit exact base-gadget arithmetic and all required pre-dominance exponent checks have also passed the separately implemented replay identified above. The combined uniform-tail theorem (5) follows from the reviewed and accepted inputs. The remaining earlier widths, general rectangular formats, and geometric formalization are outside this theorem.
