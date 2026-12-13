# Square H2 via separately checked binary elimination steps

The exact target is unchanged. Starting from the previous list of 87, 13 individual grid witnesses have been verified, giving 74 outstanding seed problems. Each seed uses the original zero-one tangent construction and the exact ceiling rank r. The earlier compressed Gram case tests are one sufficient route. A direct binary proof bypasses the relevant Gram test.

## Checkpoint lemma

For fixed width and mask, a state comprises the packed matrix of remaining rows, the remaining pivot program and the bit mask of eliminated coordinates. The function advance performs n successive transitions. A required pivot without the indicated bit returns none. The lemma PivotSteps.append is by induction on n. If advance returns the state z and the sweep from z succeeds on m more steps, the ordinary sweep from the original state succeeds on n+m steps. Padding steps follow the original skip rule.

In each Cut file Mathlib's eval% supplies only a proposed numeral tuple for each intermediate state. Its value is not trusted. For each transition the theorem step explicitly proves advance ... = some ... with decide +kernel. The final part of the sweep is proved in the same way. Changing a candidate state therefore requires a new proof of the exact equality. No compiler-correctness axiom is used. The selection and masking theorems then give a trivial mod-two kernel for the full integer Jacobian. LiftTwo.of_kernel supplies the single bounded tuple valid for every target tensor.

| a | m | r | Dimension | Marked coordinates | Pivots | Steps including padding |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 17 | 69 | 2890 | 420 | 2470 | 2470 |
| 9 | 18 | 68 | 2916 | 387 | 2529 | 2530 |
| 13 | 15 | 72 | 2925 | 716 | 2209 | 2209 |
| 14 | 15 | 75 | 3150 | 588 | 2562 | 2562 |
| 11 | 17 | 74 | 3179 | 473 | 2706 | 2706 |
| 13 | 16 | 78 | 3328 | 559 | 2769 | 2769 |
| 15 | 15 | 79 | 3375 | 645 | 2730 | 2730 |
| 12 | 17 | 79 | 3468 | 528 | 2940 | 2940 |
| 14 | 16 | 82 | 3584 | 616 | 2968 | 2968 |
| 13 | 17 | 84 | 3757 | 585 | 3172 | 3172 |
| 9 | 21 | 81 | 3969 | 392 | 3577 | 3577 |
| 14 | 17 | 88 | 4046 | 644 | 3402 | 3402 |
| 13 | 18 | 90 | 4212 | 611 | 3601 | 3604 |

## Scope

Fixed74.exact_iff is an equivalence between SquareOfficial.H2 and the list in pending74.csv. Fixed74.for_width and initial are unconditional on ranges that need no unfinished seed. Fixed74.totals gives 249 local tests and 123823 rows including the 74 common products. Hence the sufficient Gram approach now has 323 products. Fixed74.exact_of_all still requires the computation it refers to. No general proof or submission is claimed.

Covered75.above13 reduces the list for the axes starting at 14 to 32 pairs. Its proof explicitly checks the uses relation for all 37 previous exceptional widths. In particular (14,19) follows by width propagation. Covered75.exact_of_mixed allows more direct witnesses to be mixed with pointwise banded checks.

The (13,18) certificate uses 24 bits per row index and coordinate instead of 12. Wide supplies the corresponding decoder and a proof of its selection rule. Fixed74.wide_range proves the index bounds for the remaining 74 cases. It does not estimate the memory used by kernel checking.
