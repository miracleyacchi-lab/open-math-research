# Slim direct discount, selected module compilation

`PairLight41.lean` passed a single Lean 4.33.1 compiler invocation
(`-M3500 -j1 -DwarningAsError=true`, 36.508 s). The gate at launch
was at least 4,450,000 kB MemAvailable. Its five audited declarations
use only propext, Classical.choice, Quot.sound. It used the previously
built imports and is not a clean dependency rebuild or independent
`leanchecker` replay.

`full_grid` has the same statement as Chart41's direct full-grid
application, with a 51-source project closure rather than 177.
The 50 prior source identities are pinned and checked. The newly
compiled `interval_grid` admits different widths in one interval
without assuming divisibility of the final width. For (j\ge2),
(a\ge j+1), (6\le P\le Q), (j(Q-1)+1\le b), and
(abP\le j(P-1)(a+b-2)+PR), it proves `GridSpan a b c R` whenever
(Pn\le c\le Qn) and (j(c-n)\le R). No assumptions about any
unchosen geometric configuration or auxiliary rank tests remain.
This is an explicit sufficient region, not complete H3. It does not
include the separate triple-discount combination.

Restore `Chart41` with manifest SHA256
`a9f337e133cb175d9c4ab2a4a99bc85ab92c03b338fe571d2e758e79237ee27e`.
Copy the modules listed in `ORDER` into a clean flat build directory,
using the terminal source in this packet. Check `SOURCE_SHA256`,
then replay in that order with Lean 4.33.1 and mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. `EDGES.tsv`
includes standard import edges not counted as project sources.
There is no generated finite certificate in the added terminal.
