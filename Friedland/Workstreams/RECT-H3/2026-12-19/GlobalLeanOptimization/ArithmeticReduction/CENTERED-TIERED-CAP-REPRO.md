# CENTERED paired capacity simplification (mathematical / finite audit)

The exact original paired roster is the 28,335 shapes selected by the original
December 16 `centered.py`; all 983,129 raw receiver rows are accounted for.
None of these results alone closes a full CENTERED field or constructs a Plan.
Original `centered.py` SHA-256:
`854d4d46dcd421e5ff2ecd5a37ed56b760e5ec8360c71b9ea55fbfffb822eac5`.

- `python census-simple-caps.py /path/to/research`: actual packet mask and
  sorted loads, exact slot-capacity replay, classification, and explicit
  fallback split positions. `cap-census-final.log` is the output. No fallback
  requires more than two overlap rectangles. Only the smallest capacity
  leaf should be used for each receiver; Lean does not need sorted data if
  certified cardinal cutoffs are supplied.
- `python census-moment-divisibility.py /path/to/research`: mask-independent
  degree and first-moment tiers, deterministic cyclic primitive totals and
  delivery check, and exact intersection with the divisible-rank route.
  This code does not call the packet selector, hence does not prove that masks
  attaining the target totals exist. Those remain separate proof obligations.
- `python census-cut-keys.py /path/to/research`: projected counts for the
  residual cardinal cutoff queries when removing divisible-rank and
  mask-independent tiers. Distinct key = (owner size, degree, tail width,
  original bit mask, primary/secondary polarity, threshold). Only arithmetic
  query count, not measured Lean work or an official checker result.

One/two rectangles: let ell=m+n-e, choose 0≤r≤ell, and use low-tail cutoffs
for W at r and ell, Z at ell-r and ell. If W_r+Z_ell≤K and W_ell+Z_(ell-r)≤K
and both individual maxima are ≤K, every padded capacity threshold holds.
Zero-cut positions can be omitted, never indexed as negative arrays. The
actual greedy splits for the 36 fixed-midpoint misses are stored in the log.

First moment: each weight has 0≤w≤D+1, and let T be an upper bound on
sum(w-1), assuming w natural. For an interior threshold t≥2, at most
min(m,floor(T/(t-1))) weights reach t, and none when t>D+1. The two weighted
first-moment envelopes imply exact canonical histogram guards if their sum
fits the available e slots at each t. Budget primitive yields T−Y and Y for
opposite color sides once the original raw packet totals are proved.

Lean all-scope proof constants are in the `*Audit.lean` sources. Only the
logs with zero exit both for strict Lean and independent leanchecker are
machine-verified. The existing guarded runtime is unchanged.

## Machine replay

Use Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
with previous CENTERED arithmetic audit's original dependencies. Compile
in this order: `CenteredOverlapAudit`, `CenteredOverlapReceiptAudit`,
`CenteredCacheAudit`, `CenteredPrefixAudit`, `CenteredUniformCapAudit`,
`CenteredBoundedWeightAudit`, `CenteredRectangleCapAudit`,
`CenteredMomentCapAudit`, `CenteredMomentReceiptAudit`,
`CenteredBudgetSimplificationAudit`, `CenteredCutReceiptAudit`,
`B26_103_205`, `CenteredCutActualAudit`. For each, run
`lean -j1 -M3350 -DwarningAsError=true -o M.olean M.lean` then
`leanchecker -v M` with scratch artifacts and pinned dependencies on
`LEAN_PATH`. Retain the existing shared lock and 4,450,000 KiB available
memory floor. Actual shape inputs can be regenerated with
`python gen-new-bench.py /path/to/research "$PWD" 26 103 205` and
`python gen-cut-actual.py /path/to/research "$PWD"`.
