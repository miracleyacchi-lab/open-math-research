# Checked modules

## A genuine unbounded first-axis terminal, not an extrapolated test

**Lean, directly checked.** In `RectangularH3.Wide29.Forest39.Splice`,
`unit25` states the rectangular integer-grid witness `GridSpan 25 b c
(expected 25 b c)` for **all** `Strict 25 b c` with
`deficit 25 b c = 2*(b+23)+1`. There is no lower threshold on b apart
from that of `Strict`. The uniform `line25` conclusion is an actual
local `Scaled` for every q ≥ 40, not a local dimension budget.

The two finite packed matrix checks use the ordinary Lean kernel.
Through `Ticket.redeem` they give `Progression 23 2 36` and
`Progression 23 2 37`; applying `every` covers the parity gap for
all q ≥ 40. The proof of `Progression` is the earlier independent
width-insertion argument. It does not infer unbounded rank from the
finite checks. `Flow.one` uses the actual chart-to-packet and grid
lifting theorems at the same critical rank.

For s ≥ 23, put L = b+s, l = s+17, E = 2L+δ. The starting inequality
5l ≤ c in `Invoice.tilt_start` now needs no polynomial expansion at
the translated vertex. Since δl ≤ L, b ≥ s+2, and R+2s+δ=sb,
one has R ≥ 23b−2s−δ ≥ 22b−3s ≥ 10l+11 and (δ+1)l ≤ 2L.
If c < 5l, then (2L+δ+1)c+L ≤ (10l+11)L ≤ RL, contradicting the
strict side of the ceiling. Together with 6l ≤ 5L+1 at δ=1 this
permits the unconditional unit-offset transfer. The optional non-unit price gate is deliberately outside this packet.

**Certificate cost.** The 36 entry is unchanged. For the 37 entry
the equation matrix A has n=94 and entries at most 350000; use
base 2^42 instead of 2^64. The inverse coefficients are extracted
from a 17-bit natural and are therefore bounded by 131072, without a
second finite scan. The kernel verifies that 94·350000·131072 is less
than 2^42 before using the packed-product transfer. All finite guards
are still required by the `Ticket` type, including the actual row
equations, modular inverse and nonzero observations.

**Open.** Separate two-row first-axis insertion and alternate entry
checks are needed for the proposed all-a theorem. No claim of
independent replay, official acceptance, the whole `outer` field,
or full H3 is made.
