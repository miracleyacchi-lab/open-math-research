# A reusable first-axes strict terminal exit

Original proof pinned at `76144e3301b495a64930ed9e505623ee345565ef`.
`BoundaryPlateau.lean` is the unchanged
`Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/BoundaryPlateau.lean`.
The dependency `SliceLift` is the already verified Wave 104 copy, and
`PaperOrder126` is the fixed early-first adapter. `INPUT_SHA256` records
unmodified existing imports and their local compiled objects. This round only
adds `FirstAxesTerminal127.lean`.

The actual grid result `firstAxes_terminal127` applies to a strict format
\((a,b,c)\) in row 2 (\(a\le12\) and \(c\ge L+5\)) with deficit \(E\le L\).
Its proof uses `Boundary.strict_terminal_grid`, not an assumed full
`PaperRows` value: the inherited one-slice construction yields actual
critical-rank tangent span, then interpolates on the bounded grid at the
current size. It does not require equality \(c=(a-1)(b-1)\). For example,
at fixed \(a=4\) and any \(b\ge6\), the strict formats
\(c=3b-4\) lie in the strip: \(L=b+2\) and
\(E=\lfloor4bL/(4b-2)\rfloor=L\). The late-gap guard \(L+5\le c\)
holds there. The infinite strip is therefore not vacuous.

The checked equivalence `firstAxesCell_iff_offTerminal127` replaces the
first-axes obligation of `PaperRows P` by the same obligation with the
additional hypothesis \(L<E\). It keeps `Need P` (strictness, scope,
critical-plateau cap, and the exact prior filter), \(a\le12\),
and \(L+5\le c\); all other row signatures are untouched. The replacement
locally discharges that sufficient exit but is **not** a proof of the full
first-axes field or official theorem. There is no new sampled rank result,
model claim, GitHub update, or submission.

For replay, put the pinned Lean and leanchecker on PATH and set
`RESEARCH_LEAN_PATH` to the colon-separated archived object roots (including
the pinned mathlib objects), and `LEAN_LOCK` to the shared verification lock.
Then run `bash replay.sh BoundaryPlateau FirstAxesTerminal127`. The guard
requires 4,450,000 KiB MemAvailable per module; Lean runs with `-j1 -M3350`
and bounded time. The scripts measure wall time and peak RSS and run Lean's
independent checker after each compile. Source and textual receipts are in
`SHA256SUMS`.
