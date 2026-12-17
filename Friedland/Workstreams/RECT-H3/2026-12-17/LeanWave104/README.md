# Rectangular H3: the divisible branch and checked subset increments

Parent da01b93f62a7853372ff15106e75086933e9b5fa. The target is the
unchanged integer-grid proposition at the third gap c=a+b+1.

- **Divisible:** `third_gap_divisible_grid104` proves the original
  `GridSpan` statement for every (4≤a≤b) with `a ∣ R`. The exact
  deficit computation forces (R=am), (b+1=2m) and (m≤a). The
  original owner labels are all of size (m); a single cyclic transfer
  then satisfies the actual geometric theorem. No geometric premise
  and no width cutoff remain on this branch.
- **Exact cutoffs:** `ThirdSmallExactGates104` proves the necessary and
  sufficient direct-four rank tests for a=5,6,7,8, rather than testing
  a finite sample of widths.
- **Pointwise transport:** `ThirdPointwiseVerifiedSubset103` and
  `ThirdPointwiseVerifiedIncrement104` prove literal `GridSpan` for
  the earlier 347 and the new 256 original dimension pairs. The
  increments use disjoint slices of the same pinned table, and the
  dimension audit separately checks pair uniqueness. 603/7,995
  records now have exact grid proofs; 7,392 records have not been
  covered by this replay. This is not an exhaustive finite selector.
- **Small axes:** the fifth-axis case (5,21,27) at rank 56, and
  the initial width bands a=6,b=6..18, a=7,b=7..19 and a=8,b=8..20
  have actual GridSpan proofs via small split routes.
- **Canonical:** the independent-slice and actual crossed-row matching
  arguments are both checked. The matching theorem proves the original
  GridSpan conclusion whenever c*t≤R, f(t)≤E≤t*L and t<a. The
  canonical nonnegative region with R<c*t remains open.

The exact dispatcher now supplies its divisible, direct-four (above the small axes), and analytic pure branches from genuine GridSpan theorems. Its remaining hypotheses are explicit.

**All first-axis-eight widths are closed** by `third_gap_eight_all104`.
The bounded interval 8≤b≤37 is proved by typed split routes; the exact
direct-four gate proves b≥38. The merged theorem covers arbitrary b≥8
without a geometric assumption.

An exact official-checker dry run of the archived **reduction** was
staged against the current pinned upstream. Its lint passed; a checker
verdict was pending at this snapshot. This is not a proof submission.
The broader finite rectangle, the remaining canonical region, and the
full official H3 statement are not closed.

The overall run remains **3/13 complete PaperInputs fields, 76 larger
planning bundles remaining**. There is no public PR or H3 submission.
