# Extending the single-pole argument by coordinate restriction

Target [rectangular H2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.lean). This uses the actual single-pole chart from [AlignedSingleProduct](../../../../../ResearchVerification/Friedland/RectH2/AlignedSingleProduct.lean) and extends the [direct capacity proof](../unequal-and-capacity/PROOF.md).

## Rank bound

For binary lengths the old kernel has dimension $AD$. Its free block is an arbitrary $A$ by $D$ matrix $Z$. Select $F=\min(G,A)$ of the $G$ left output rows, and $E=\min(B,D)$ of the $B$ right output columns. All occurrences of a group letter in a count refer to its cardinality.

Take a left selector $f:G→A$ that is injective on the selected rows. This exists whenever $A>0$ or $G=0$. On the right, let $r:E→B$ and $h:E→D$ be injections. Prescribe the right moment matrix $M$ with a one at $(r(i),h(i))$ for each $i$ and zeros elsewhere. The original regular right pole theorem realizes this matrix with the actual factors. On the selected rows $l(g)$ and columns $r(i)$ the resulting repair equals $Z(f(l(g)),h(i))$. The coordinates are all distinct. Any $F$ by $E$ target can therefore be filled on these positions and extended by zero elsewhere.

The composite of the actual repair and output restriction is surjective. Its kernel contains the kernel of the full map. Rank-nullity bounds the latter dimension by

$$
 AD-\min(G,A)\min(B,D).
$$

This is sufficient whenever the bound is at most the number $p$ of owned labels. No claim of surjectivity on the full output space is needed. The original mixed-weight open, diagonal tests, deformation and finite-grid transfer are unchanged. `binary_aligned_witness` is recovered by specializing $G≤A$ and $B≤D$.

## Exact scope

In the direct full-owner case, the new theorem `SelectedPole.direct` yields the original bounded grid when both quotients are zero and the bound is at most $r$. In the local unbalanced case $G<A$ and $D<B$, so the right bound becomes $(A-G)D$. The theorem `SelectedPole.local_fit` proves this case for $(A-G)D≤p$.

The conditional theorem `exact_of_product_gates` retains two inputs. Its outside-strip input is restricted to the previous residual cases with the additional condition that any zero-quotient instance must exceed the selected-product budget. Its unbalanced input requires only $(A-G)D>p$. This does not supply the general structured multi-pole repair.

For the diagnostic range $5≤b≤500$, $b+2≤c<2(b-1)$, [check_counts.py](check_counts.py) counts 1,649 additional pairs beyond the 453 and 9,195 identified at the previous step. Each pair is assigned to its first applicable direct criterion. These are accounting checks, not assumptions or finite replacements of the general proofs.

## Reproduction

The [generator](build.py) checks the SHA-256 of the precise previous compact body. It replaces the specialized single-product proof with [the restriction argument](RestrictedPole.lean), passes the smaller test dimension into the same scalar tests and tangent proof, derives the old aligned interface, then appends the [new endpoint](SelectedPole.lean). The original modules stay intact. The generated file is checked from source independently of this rewriting process.

From the repository root run `python3 Friedland/Workstreams/RECT-H2/2026-12-13/selected-single-pole/build.py /tmp/RectPole.lean` with a fresh path. For the separate endpoint import use `--geometry /tmp/RectGeometry.lean` instead, compile the resulting module and put its directory on the Lean search path.

## Verified artifact

The single Lean body is 515,358 bytes, SHA-256 `0bf7f5d2e60f313f38bf99647df38f2c7381a34b63ba0dec4d08e243db9c4499`. A fresh generation compared byte-for-byte equal. The upstream restricted code scan passed. Lean 4.33.1 built the whole file in 172.9 seconds with one worker, automatic implicits disabled and warnings as errors. Leanchecker replayed it independently in 47.6 seconds. A separately imported audit module confirmed definitional equality to the official H2 by reflexivity, printed the final theorem type and checked 13 declarations including the equality. Only propext, Classical.choice and Quot.sound occurred. The two missing mathematical inputs remain explicitly quantified. The earlier [focused run](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49101828455) covers BinaryDetector and DirectCapacity only.
