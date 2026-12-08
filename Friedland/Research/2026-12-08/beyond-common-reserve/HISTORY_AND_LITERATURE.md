# Historical provenance and primary-literature comparison

2026-12-08 JST. Current main readback:
`bee8349fe4b3866e8f0d0310abadb1a4771b01dc`. This note compares the
completed continuation with the retained project history and directly
reopened primary sources. It introduces no new external proof dependency.

## 1. What the historical review covers

The earlier [history audit](../ci-stability-and-universal-detectors/HISTORY_AND_SCOPE.md)
and [literature audit](../ci-stability-and-universal-detectors/LITERATURE_AUDIT.md)
remain the detailed records. At their pinned snapshot, the ledger
inventory covered **329 headings and 1,148 distinct Markdown
destinations**. The migration reconciliation checked **1,322 Friedland
aliases resolving to 1,105 canonical contents**, including full hashes,
Git blobs and byte lengths, with no missing or mismatched contents.
All **41 chat-catalog Git blobs** also matched. These are the recorded
snapshot counts, not a new count of the subsequently extended ledger.

This provides catalog and source-integrity coverage. Mathematical review
concentrated on the actual-map, detector, parity, critical-count and
deformation chains used here. It does not mean that every archived
calculation was rerun, every historical Lean file was compiled, or all
archived arguments were independently reproved. The literature comparison
below is targeted; no exhaustive worldwide search or priority claim is made.

## 2. Exact advance over the retained detector and tail chain

Here a is odd, a>=257, and the critical count is
`R_a(m)=ceil(am^2/(a+2m-2))`. The distinction between a component
receiver and universal detection of the entire core conormal is essential.

| Stage | Established scope | Both-parity consequence |
|---|---|---|
| Retained linear-surplus work | Full nu1 cap `5gamma<=3a`; paired 5/7/9 scalar receivers through the component cap `9gamma<=5a-20`, with the high-projection input still missing | The `5a^2/6+O(a)` improvement covered one parity and specified extra bands; the preceding uniform both-parity tail had leading coefficient 1. |
| Frozen cap-128 bundle | Full actual nu3 detection at `9gamma<=5a-128`, including the missing high projections | Both-parity `9a^2/10+O(a)`; exact start 66,719 at a=257, while the older union retained 65,666. |
| Present cap-20 intermediate | Sharper relation-stratum proof makes the old component cap a full universal cap | Same leading coefficient 9/10, improved exact start 60,865 at a=257. |
| Present full intersection | Large projections, inside-reserve small projections, first stripes, coupled 8/10 blocks and ordered joint determinant all proved | Both-parity `5a^2/6+O(a)`, exact start 55,210 at a=257. |

The final [full theorem](FULL_UNIVERSAL_DETECTOR.md) proves
`45gamma<=29a-464` and `11gamma<=7a-epsilon`, including all
`5gamma<=3a`. Its exact sufficient endpoint is

\[
K_3^+=\min\{\lfloor(41a-116)/45\rfloor,\lfloor10a/11\rfloor\},
\qquad G_3^+=4K_3^+-3a.
\]

The [exact tail](FULL_THREE_FIFTHS_TAIL.md) retains
`T_+(a)=max(M1(G1),M3(G3+))`. For every odd a>=277 this equals the
previous nu1 start M1(G1). Ten exact smaller axes complete the sufficient
**both-parity** bound, valid for every odd a>=257,

\[
m\ge\left\lceil\frac56a^2+\frac{11}{18}a+13\right\rceil.
\]

The point count is exactly R_a(m), with all three original tangent arms
and factors in `Fin(2am^2+1)` fixed before the target tensor. All older
tails, bands and isolated formats remain in the union. Component notes
recording an unresolved global allocation describe their intermediate
stage; that obligation is closed by the final theorem and
[ordered allocation proof](relations/GLOBAL_ORDERED_ALLOCATION.md).

## 3. The parallel collision-normalized jets branch

At the current main snapshot, the
[collision proof](../collision-normalized-jets/PROOF.md),
[executed audit](../collision-normalized-jets/AUDIT.md), both Python
implementations and the raw
[CollisionDifference Lean source](../../../../ResearchVerification/Friedland/CollisionDifference.lean)
were read directly. The branch gives an exact actual-row normalization
for `x_i(t)=x_I+t u_i`, determinant divisibility and a saturation
obstruction, together with an attainable-kernel criterion. It explicitly
requires a **joint** mixed minor on the limiting conormals; isolated
cluster ranks do not supply it.

Its recorded near-cube controls use G=1,3,5,7 with
`m=3(G+1), a=m-1`, and joint ranks 10,22,34,46 over the stated finite
fields. The raw implementation also checks the cross-row identities
and unreduced tangent matrices in the indicated smaller examples.
These are finite actual witnesses and a general criterion; the branch
states no all-G nonzero joint minor. Its Lean module proves two linear
difference/span-membership lemmas, not the full geometric criterion.
This is a complementary route near the cube, while the present theorem
gives a uniform large-width tail. Neither branch is relabeled as the
other's missing all-dimensional result. The stored collision audit's
full-local proof hash is distinguished from its condensed committed
proof; current bytes are pinned in this note's source manifest.

## 4. Primary sources reopened and their precise relevance

| Source | Checked statement and implication for this continuation |
|---|---|
| [Friedland, arXiv:0805.3777v5](https://arxiv.org/html/0805.3777v5), Conjecture 5.1 | The critical three-factor generic-rank conjecture has the explicit `(3,odd,odd)` exceptions. Generic rank, maximal rank and the fixed-factor tangent interface are distinct statements. |
| [Abo–Ottaviani–Peterson, arXiv:math/0607191v3](https://arxiv.org/html/math/0607191v3), Definition 3.2, Theorem 3.5 | Superabundant induction requires the smaller actual partial-tangent statements to be true. Dimension totals or separately nonzero local minors do not establish joint actual rank. |
| [Bruzda–Friedland–Życzkowski, arXiv:1912.06854v4](https://arxiv.org/html/1912.06854v4), Conjecture 4.12, Section 4.5 | Restates the conjecture and records numerical verification in the critical range through largest dimension 20. This supplies no arbitrary-dimension theorem. |
| [Blomenhofer–Casarotti, arXiv:2312.12335v2](https://arxiv.org/html/2312.12335v2), Theorem 4.8 | For the ordinary Segre case, the upper bound is `N/D+D`, with `N=am^2`, `D=a+2m-2`. Its additive gap does not give the exact ceiling required here. |
| [Jagiełła–Jelisiejew, arXiv:2604.24879v3](https://arxiv.org/html/2604.24879v3), Section 1.5.2 | The September 2026 text explicitly treats general Segre nondefectivity as open. Concise-secant/fiber methods are relevant alternatives, without an all-dimensional fiber witness for the present target. |
| [Cruickshank–Mohammadi–Nixon–Tanigawa, JLMS e70633](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70633), published 23 July 2026, Sections 4.3 and 6 | Gives rigidity/identifiability methods and a packing-type sufficient condition with additional hypotheses. Its Segre discussion explicitly retains the general open problem. It is not used as a full solution or imported proof dependency. |

The [official Formal Conjectures source](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/)
was also reopened directly: `isGenericRank_of_le_critical` remains tagged
`research open`, with its stated hypotheses and a `sorry` proof placeholder.
The prior PR-by-PR source comparisons remain in the inherited literature
audit; their recorded statuses are not promoted to a new current API poll.

## 5. Proof and verification boundary

The final full detector and tail have independent paper audits and exact
executable controls. The new geometry is not claimed to be Lean formalized.
The remaining assigned-parent widths below the retained tails, for
unbounded odd a, are still unresolved here. The newly inspected literature
and collision branch add context and possible methods; **none is a new
external proof dependency** of the completed tail. Current local source
hashes and reopened public URLs are in `HISTORY_SOURCE_MANIFEST.json`.
