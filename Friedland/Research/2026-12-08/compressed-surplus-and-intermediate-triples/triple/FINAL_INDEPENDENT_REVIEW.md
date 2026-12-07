# Final independent review of the compressed tail and graph interpolation

2026-12-08 JST. Reviewer: `literature_audit`.
This is a mathematical audit of the integrated `../PROOF.md` and its identified supporting notes. It does not claim Lean-kernel verification, acceptance of the assigned parent, or an exhaustive literature review.

## Outcome

The integrated argument passes this independent review. Its conclusions have the stated ranges:

- Every odd `a>=13` is covered at every integer width `m>=2a^2`, with the sharper sufficient start L(a) specified in the proof.
- Every odd `a>=17` is covered at every integer width `m>=ceil(3a^2/2)`.
- The exact intermediate graph formula holds for integers `s>=1,e>=0`, `b=2s+e`, `t=3s`, `c>=max(b,3s)`, and every nonnegative integer E.
- Its global gluing gives the stated critical-divisibility class and the perfect subfamily `a=2s+1`, `m=s(2s-1)` for odd `s>=3`, together with the stated finite forward intervals.

These conclusions concern the original three-arm tangent map and imply its fixed bounded-factor witnesses. They do not close all pre-tail widths or the original assigned parent.

## 1. Compressed detectors and one common core

The earlier detector audit in `MIXED_PROFILE_DETECTOR_AUDIT.md` checks the actual E-variable elimination, homogeneous ranks, scalar responses, and mixed-profile determinant. The exceptional five-slice row contributes a nonzero polynomial in one scale R: its distinct powers have nonzero Vandermonde cofactors. Finitely many ideals admit one common positive R. The named first covectors span a fixed space, so their common support kernel is independent of this choice.

The mixed marks, reserved covector bases, and support spaces are fixed before the Borel argument. Different ideals may have different actual pure blocks. Freezing each such block gives nonempty polynomial rank opens on the same restricted mark space; these meet the proved core-rank open. There is no inference of independent abstract detector rows merely from dimensions or from their joint span.

The constructive replacement for independent first factors is sound. Its four-sector tangent identity is exact. Under the pair-core gate, all pair residual positive parts are untruncated, including the t=0 and t=1 cases. The central tangent rank open and three pair-product rank opens coexist. This provides the exact expected core where claimed, allowing dependent individual first vectors.

## 2. Relaxed cores: exactness is not overstated

For the four boundary cases, the argument uses the actual restricted core instead of substituting its expected dimension:

| a | Surplus | Expected Z | Actual restricted-core statement used |
|---:|---:|---:|---:|
|17|5|915|`dim K=975`|
|21|7|1827|`dim K=1841`|
|23|7|2457|`dim K=2513`|
|29|9|5157|`dim K<=5181`|

At a17 and a23 the central pair construction fills its ambient space. At a21 the pair construction attains central tangent dimension112, and the rank-seven matrix-flattening bound proves it cannot exceed112. At a29 only a central witness of rank at least696 is used; equality is not required or asserted.

Borel confinement and detector stacking apply to the actual stable core K, independently of whether its dimension equals Z. For a fixed core they attain residual `[dim K-gamma*q]_+`. A bound `dim K<=Kbound` therefore gives an upper bound `[Kbound-gamma*q]_+` for the unrestricted generic conormal. The integrated proof correctly does **not** assert unrestricted equality when that expression is positive. All four applications use its zero value, so they produce full-span certificates.

## 3. Critical counts, parity bridges and the clean bounds

With `D=a+2m-2`, `C=a(a-2)^2`, the exact identities are

\[
4Z=C-\gamma(2a+\nu-4),\qquad
4\{(aq+k)D-am^2\}=\gamma D-C.
\]

Thus the count is the required ceiling precisely when

\[
(\gamma-4)D<C\le\gamma D.
\]

I checked the available leading levels, their opposite-parity companions, and the four repaired starts. All smaller positive levels in the same congruence classes have the stated expected-core construction. The extra a15 start uses surplus three, rather than the unavailable formal surplus five.

Both width-one orientations are valid. In the reverse orientation the target block index is q+1; it is not q. At the first target where the smaller direct surplus is superabundant, that direct construction replaces the border count, which would be one point too large. The inherited width-one capacity holds throughout each bridge. The same-parity intervals use the strict endpoint

\[
q\le\left\lceil\frac{Z+E_\nu}{d-4}\right\rceil-1
\quad(d>4),\qquad E_\nu=2a+\nu-4.
\]

The next surplus has core value `Z+E_nu`. These endpoints are about critical counts; repaired cores change the initial spanning threshold, not this ceiling calculation.

The rounding estimate

\[
L<\frac32a^2-\frac a2+9+\frac{24}{a-4}
\]

is correct. It is below `2a^2` in the stated ordinary range and below `3a^2/2` for `a>=21`. The separate starts, including `L(17)=399` and `L(19)=541`, establish the stronger clean bound for every odd `a>=17`. Neither claim is inferred by extrapolating the arithmetic examples.

## 4. Broadened graph theorem and global application

The extension from one singleton to e singleton B coordinates preserves the proof. At an own marked column there are s-1 foreign graph lines and e planes of dimension two; unmarked columns retain s graphs and e full copies of the first dual space. Foreign-line independence holds on one common eigenbasis/eigenvalue open.

Each graph or unmarked singleton tile is killed by an actual rank-three product evaluation. In a marked singleton tile the first of two probes has rank three and their joint rank is six. The only common kernel would lie in all three planes, whose normals form a basis. Different tiles have disjoint support. Consequently every prefix gives the claimed optimal rank, including the empty-list endpoint `s=1,e=0,c=3`.

For the global divisibility application, if `r=R_a(m)=sm`, `a>=3`, and `m>=a+1`, then `2s<=a` and `3s<=m`. Failure of either condition would make r exceed its defining rational value by more than one, contradicting the ceiling property. These are exactly the pair and graph capacities needed after splitting an m-axis. The local nonzero minors coexist on actual allocated factors. The perfect subfamily and its two forward intervals have the stated exact slacks and satisfy the inherited border capacities.

This theorem does not include the skew partial defects at `(b,t)=(3,4)`. The pure pair/triple allocation obstruction at `m=a^2` also remains valid. The concurrent overmarked-square result has been checked for compatibility separately in `CONCURRENT_OVERMARKED_SQUARE_REVIEW.md`; its reported 82 template tests were not rerun here and are not a dependency of our proof.

## 5. Original bounded-factor quantifiers

I checked the assigned parent copied in `../sources/ASSIGNED_PARENT_CONTEXT.lean`. It requires fixed x,y,z with entries in `Fin(2am^2+1)` before quantifying the target tensor, and permits only the linear preimage coefficients to depend on that target.

For every square full-span conclusion here, an `N by N` minor of the original Jacobian, `N=am^2`, is a nonzero polynomial of total degree at most2N. It therefore has a nonzero value on the product grid `{0,...,2N}`. This gives exactly the required fixed integer factors. Surjectivity supplies the later linear preimages. The use of the original Jacobian avoids any denominator, coordinate-change, or restricted-model issue at the final grid step.

Dominance of the rank-r parametrization and the dimension bound for r-1 summands then give generic rank exactly r. This concerns generic tensor rank and a fixed tangent expansion of every target; it does not claim that every target has tensor rank r.

## Review corrections and status

The integrated text now treats the eigenvectors as vectors in A for the dual of the graph operator on A*, declares the graph parameters integral, and limits the final grid transfer to square full-span conclusions. The arithmetic interval endpoint is the unambiguous expression recorded in Section3 above. These are precision corrections to the same proof, not new mathematical assumptions.

No further geometric gap or substantive error was found in the combined chain. The conclusion is a paper-level independent audit using the explicitly inherited geometric inputs. No additional broad searches or duplicate rank tests were performed for this final review. The original parent and its complete geometric Lean formalization remain OPEN.

## Frozen reviewed snapshots

SHA-256 of the reviewed files, after the precision corrections above:

| File relative to the bundle root | SHA-256 |
|---|---|
| `PROOF.md` | `1035e25638297dc2e08e8fa29c2b9000a5314eba872480f2fd3ffaf425bbf5f1` |
| `core/COMPRESSED_NU3_SCALAR_COPY_PROOF.md` | `06bd20263c495b46c02bb27cb44959b65b1927f1a15be45a0b3f52d2d85bd614` |
| `core/RESTRICTED_CORE_WITH_DEPENDENT_FIRST_FACTORS.md` | `36bc8a46227cd5988e6823c2baca32ed811400582cdfc01655ae27311abee60d` |
| `core/DEFECTIVE_CORE_A17_SURPLUS5.md` | `c68ea5de6a9e2a2c36efff02099d03b5a3888e5570ae047bcce77f69e59a3300` |
| `core/INTERMEDIATE_TRIPLE_FAMILY_AUDIT.md` | `5a3083c66da7de7b3a77a2688c472b43f27767c8da4e4d554d7a8db46acc8192` |
| `arithmetic/COMPRESSED_QUADRATIC_TAIL.md` | `fca2c0f391b5217b37f98214cd8bfe3093a4f2f5ecd6e880b0598972dbd7242e` |
| `arithmetic/INTERMEDIATE_GRAPH_TRIPLE_THEOREM.md` | `4419ac9c4f660c1ab226415729063209f4061ba9a6a13f354e41eeb228e16a4c` |
| `sources/ASSIGNED_PARENT_CONTEXT.lean` | `93e0d7f48cf6cade05e5e7b0f1deb5df604fd31a25dabc2a75af9755299b525b` |
