# Three more exact critical-rank plateaus (Lean verified)

`PairPlateaus42.lean` passed one guarded Lean 4.33.1 compiler invocation
with `-M3500 -j1 -DwarningAsError=true` in 38.924 seconds. The launch
gate was 4,450,000 kB MemAvailable; saved logs audit the 3 endpoints
and keyed router with only standard axioms. Existing imports were reused.
No independent Leanchecker or fresh full dependency replay is claimed.

| axes | third axes, inclusive | exact rank | deficit key |
|---|---:|---:|---:|
| 15,64 | 416–419 | 811 | 149 |
| 18,50 | 410–413 | 776 | 124 |
| 19,34 | 312–315 | 556 | 90 |

The three upper endpoints use the actual-tangent-space
`PairFamilyChart39.Discount.triple_grid`; no numerical rank claims
or unverified certificate are imported. `range_of_top` projects
the complex span to a smaller third axis at the same critical rank
and uses the existing bounded integer grid theorem at the smaller
dimensions. `keyed` proves the exact bounded-grid proposition
`GridSpan a b c (expected a b c)` on these three keys.

## Counting and scope

C-only arithmetic audits `SCALAR_CHECK.json` and `tally-plateaus42.json`
verify the price hypotheses, plateau boundaries, and distinct keys.
The latter is relative to the five checked atlas batches that the
integrated Early53Reduction imports: inside that particular narrow-wing
complement, 16,016 keys/86,847 shapes become 16,013 keys/86,835 shapes
when the keyed theorem is adjoined. This is not a claim about the global
complement for every concurrent H3 development or a modified atlas.
The separate paper note describes why pure price optimizations cannot
exhaust a coprime zero-slack family without changing the construction.

## Replay

Restore Chart41 (published manifest SHA256
`a9f337e133cb175d9c4ab2a4a99bc85ab92c03b338fe571d2e758e79237ee27e`)
and add this packet's one Lean module. All 178 project source identities
were compared against `SOURCE_SHA256`; the two imports were already
in Chart41 and the terminal goes last in `ORDER`. Build with the
same Lean version and mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. No resource benchmark is
implied for a clean build of all 178 sources. Run
`python3 audit-plateaus42.py` to reproduce the scalar check only.
`tally-plateaus42.py` takes the verified atlas/report checkout as its
single argument; the hashes of the input files are recorded in the JSON.
