# Concurrent overmarked-square result: scope and overlap review

2026-12-08 JST. This note reviews the condensed proof and execution report pinned as
`../sources/CONCURRENT_OVERMARKED_SQUARE_PROOF.md` and
`../sources/CONCURRENT_OVERMARKED_SQUARE_AUDIT.md`.
The parent fetched them after main advanced to `d5634e8`; the reported proof commit is `7662ba9`.
No concurrent scripts or rank certificates were rerun in this review.

## 1. Exact scope of the concurrent result

Its new local theorem concerns a three-dimensional first factor and equal long dimensions m, with

\[
m\ge5,\qquad t=m+u,\qquad
1\le u\le\lfloor m/3\rfloor.
\]

With E additional first-factor-only arms, it asserts exact generic conormal

\[
[3m^2-t(2m+1)-3E]_+.
\]

The condensed proof decomposes the long factors into ordinary diagonal blocks and one residual block. Its finite templates include diagonal tangent maps, cross tiles, and actual external product-evaluation prefixes. All cross tiles and all ordinary diagonal tiles have conormal dimensions divisible by three; any remainder is confined to the last residual diagonal tile. This divisibility permits a global evaluation order attaining the claimed three conditions per external arm until saturation.

The parameter-sharing argument has the appropriate form: each required nonzero local minor is a polynomial in the same actual marked-factor parameter ring, and supported external probes can be allocated to separate tiles. Their product can be nonzero without assigning unrelated abstract row spaces to shared marks. The dimension sum and the decomposition counts in the condensed proof are consistent.

The supplied execution report records 41 templates at each of the primes 1009 and 1013, hence 82 successful final template tests, together with eight direct original-map controls. It also records rejection of the known defective width-four/count-five tile. These are **reported results from the pinned source**, not independent re-executions here. This review does not certify the uninspected complete verifier from its condensed description.

## 2. Relation to this bundle's graph theorem and tail

The new local ranges are distinct:

| Construction | Relation between own point count and third dimension |
|---|---|
| This bundle's graph theorem: `b=2s+e`, `t=3s`, `c>=max(b,3s)` | `t<=c` |
| Concurrent overmarked square theorem: `b=c=m`, `t=m+u`, `u>=1` | `t>c` |

Thus the concurrent theorem supplies a different local input. The compressed-core proof and the graph proof in this bundle do not depend on it. Including it in the research record does not change the hypotheses of either proof.

The concurrent near-diagonal application assumes odd `a>=9` and
`a<=m<=4(a-2)`. With its floor allocation it proves only a partial conormal bound
`<=k(2m-2)`. It concludes full span when k is zero or when its separate no-mixed allocation criterion succeeds. The condensed proof expressly leaves the joint rank of the remaining mixed long arms open. Therefore it does not claim full coverage of that entire near-diagonal strip.

Individual full-span formats may overlap with our broad divisibility class or previously recorded finite results. Our displayed perfect family has
`m=(a-1)(a-2)/2`, which exceeds `4(a-2)` when `a>9`; our uniform tail is also outside that near-diagonal application. This range comparison is not a literature-priority claim.

## 3. Compatibility with the obstructions

For every odd `a>=13`, the obstruction in
`INTERMEDIATE_REDUCTION_AND_OBSTRUCTIONS.md` rules out all pure pair/triple point allocations at `m=a^2`, even if every local component attained its parameter-count bound. Consequently adding more exact local partial-rank formulas cannot invalidate that allocation inequality. Also `a^2>4(a-2)`, so these obstructed widths lie outside the concurrent near-diagonal application.

The skew partial defects `(b,c,t,E)=(3,4,4,1)` and `(3,5,4,3)` are outside the concurrent local square range as well as outside our graph range. No exception has been silently discarded in combining the results.

**Conclusion.** The concurrent result is compatible with this bundle and is relevant additional prior project work. Its finite certificate executions are attributed to their source. Neither its local theorem nor its stated global criteria close the original assigned parent, which remains OPEN.

## Frozen reviewed snapshots

| Pinned source | SHA-256 |
|---|---|
| `sources/CONCURRENT_OVERMARKED_SQUARE_PROOF.md` | `97228c8f25eccea8a4c175f15780251e3b824c811be30aae60f3d203755f2fb7` |
| `sources/CONCURRENT_OVERMARKED_SQUARE_AUDIT.md` | `4a8738cc4eea1ae38a3a500fab8759e00d93e07fde8575749188e3df704e10ca` |
