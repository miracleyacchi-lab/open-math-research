# Integration: every width b ≥ a² from a = 130

**M, using inherited M+C inputs as identified below.** Let $4\le a\le b<c<(a-1)(b-1)$, $L=a+b-2$, $r=\lceil abc/(L+c)\rceil$, $E=ab-r$, $Q=E/L$, and $D=c-L$. For **every** $a\ge130,\ b\ge a^2$, the sum of $r$ genuine affine tangent spaces at rank-one points can have dimension $abc$. Hence a bounded integer-grid witness exists. The adjacent equality $c=(a-1)(b-1)$ is covered by its own published proof, not by extending a strict hypothesis.

Use the following division in order. No short or diagonal case uses a new positive-gap argument.

| Case | Proof used | Edges |
|---|---|---|
| $b<c<L$ | G66-Gale, 16/complete-short-axis-and-unbounded-ratio-three/PROOF.md, “Short third axis: complete” (M+C) | Strictly negative $D$. Only the short-third part is needed. |
| $c=L$ | 15/diagonal-threshold-and-larger-defect-free-band/BOUNDARY.md | $D=0$ is separate. Its two finite exceptional dimensions are below this theorem's range. |
| $1\le D\le29$ | TINY.md | Includes 1, 2 by the four-owner rounding identity. |
| $30\le D\le b/3$ | WIDE.md | Every integer through $\lfloor b/3\rfloor$, including equality if integral. |
| $D>b/3$ and $Q\le a/4$ | 16/half-billion-and-middle-strips/FOLDED_CROSSES.md | The pinned theorem requires $a\ge26,b\ge a^2$ and includes the ratio equality. |
| $D>b/3$ and $Q>a/4$ | TORUS_HIGH.md with TORUS.md | TORUS_HIGH also permits equality $D=b/3$; strict $Q>a/4$ is retained. |
| Adjacent $c=(a-1)(b-1)$ | 16/inclusive-boundary-and-narrower-box/INCLUSIVE_BOUNDARY.md | This is additional, not required in the strict H3 statement. |

All prior paths here are under Friedland/Workstreams/RECT-H3, with 15/ and 16/ abbreviating 2026-12-15/ and 2026-12-16/. The frozen snapshot for the integration table and TORUS papers is 460ee1606f18e241b197b20950df43c90e6314b1. The auxiliary inputs to TINY and WIDE at 3036d9ffe739d6f428cc646b8c8020516dc39e04 are 15/singleton-polynomial-bins-and-divisible-closure/PROOF.md (G49B), 16/exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md (the rounding-identity form), 16/interior-switches-and-wide-diagonal/CUBEROOT.md (original normalized theorem), 16/all-large-first-axes/SECTOR.md §§1–3 (actual simultaneous path construction and pooling), and 16/boundary-repair-and-million-first-axis/PROOF.md §1 (integer boundary repair only). At 460ee1606f18e241b197b20950df43c90e6314b1 use 16/half-billion-and-middle-strips/MIXED_FIRST_INTERIOR.md §§1–4 for the actual incidence of WIDE, not its numerical strip. The old $p\ge3\ell$ gate in SECTOR was used to secure its original local rank test; TINY instead checks the exact $p\ge\ell$ and $p-\lceil p(d+1)/\ell\rceil\ge3$ gates for CUBEROOT before using that pooling.

The TORUS papers' further inputs at 460ee1606f18e241b197b20950df43c90e6314b1 are 16/affine-fiber-and-split-global-ranks/CONTACT_FLAG.md, 16/exact-contact-flags-and-additive-band/EXACT_CONTACT_FLAG.md §3, 15/first-layer-half-square-and-cut-lattices/MOVING_RADIAL.md, 16/inclusive-boundary-and-narrower-box/EFFECTIVE_FIRST_10000.md §§3–4, 16/small-axis-and-width-free-reductions/FIRST_1000.md §1, 16/fixed-axis-and-finite-exception-reduction/{OLD_CODE_GROWTH,LINEAR_NODAL}.md, and 16/linear-outer-width/LINEAR_OUTER.md §1. The selected-plane argument, isotropic normalization and finite node counts are used, not any unstated extension of the older numerical thresholds. All new component proofs are over $\mathbb C$; no finite geometric computation is extrapolated.

For the grid conclusion the literal full minor is an integer polynomial of degree at most $2abc$ in all label coordinates, nonzero over $\mathbb C$ by the actual tangent result. Iterated interpolation on $\{0,\ldots,2abc\}$ supplies a nonvanishing evaluation.

**O / residual comparison.** Combining this with 16/small-axis-and-width-free-reductions/FIRST_1000.md, 16/linear-outer-width/PROOF.md at the same snapshot and 16/full-second-width-and-small-axis-closure/PROOF.md at 1936ed53cae4b34c0c7621bc9674300a962f2525, any remaining exception has $L<c<(a-1)(b-1)$, $E>2b$ and one of the following necessary size restrictions, before the many other gates:

- $a=5,\ 41\le b<2600$; or $a=6,\ 31\le b<60000$;
- $7\le a\le129,\ a\le b<40000a$;
- $130\le a\le999,\ a\le b<a^2$.

Thus the coarse global upper width falls from $39{,}960{,}000$ to $5{,}160{,}000$ (strict), and to $998{,}001$ (strict) in the last line. This is an outer bound only: not every listed size is open. It is not an unrestricted proof, a formalization, or a claim of official acceptance.
