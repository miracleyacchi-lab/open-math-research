# All first axes a≥25

**M+C.** For strict rectangular H3, 25≤a≤b<c<(a−1)(b−1), the R genuine affine tangent spaces can span C^(abc), with R=ceil(abc/(a+b+c−2)). A full-order literal minor gives the bounded integer-grid witness, and the generic complex rank is R. The separately archived upper equality applies if c=(a−1)(b−1).

Write L=a+b−2, t=c−L and E=ab−R. This is the full partition for a≥25:

1. a≥48 is covered by the general [FORTYEIGHT theorem](https://github.com/miracleyacchi-lab/open-math-research/blob/58927f725f961e631b70391e5c009c50cb93fe14/Friedland/Workstreams/RECT-H3/2026-12-16/fortyeight-and-hall-windows/FORTYEIGHT.md).
2. For 25≤a≤47, the earlier short, diagonal, first-through-fourth-gap and E≤3b theorems may be used. At b≥400a use the earlier linear-width full theorem.
3. If 4a≤b<400a, [BRAID_WINDOW](BRAID_WINDOW.md) covers 5≤t≤b, and [PROJECTIVE_COVER](PROJECTIVE_COVER.md) covers t>b. The former routes actual derivative rows with ordinary slots; the latter proves genuine joint-record dominance by [PROJECTIVE_RECORD](PROJECTIVE_RECORD.md) and applies the contact exclusion. Their boundary is exactly t=b.
4. If a≤b<4a, [CENTERED](https://github.com/miracleyacchi-lab/open-math-research/blob/58927f725f961e631b70391e5c009c50cb93fe14/Friedland/Workstreams/RECT-H3/2026-12-16/fortyeight-and-hall-windows/CENTERED.md) covers 5≤t≤L−6, and [UPPER47](UPPER47.md) covers c≥2L−5. The latter uses [CONCENTRATION](CONCENTRATION.md), [INTEGER_CONTACT](INTEGER_CONTACT.md) and [CROSS_COST](CROSS_COST.md) with [CROSS_LIFTS](CROSS_LIFTS.md), and finishes with finite auxiliary joint-record checks whose nonzero minors lift to characteristic zero. No interpolation across different critical ranks is used.

Thus no strict dimension with a≥25 is left. The ordinary dimension argument shows R is the minimum generic rank, and coordinatewise interpolation of a full minor of total degree at most 2abc gives the literal grid required by H3.

**O.** This packet alone does not close the a=13..24, b<65 branch. No Lean verification or official acceptance is asserted.
