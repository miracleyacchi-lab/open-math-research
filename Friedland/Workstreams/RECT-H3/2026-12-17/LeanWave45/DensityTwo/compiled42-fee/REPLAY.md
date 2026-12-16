`WideFleetFree41.log` records an actual Lean 4.33.1 compile with
`-M4600 -j1 -DwarningAsError=true`. Elapsed 52.01 s compiler / 52.25 s
guarded, peak 2,428,464 KiB. The terminal's printed dependencies are
`propext`, `Classical.choice`, `Quot.sound`. This is not a clean rebuild,
independent kernel replay, official submission or checker acceptance.

Verify this packet with `sha256sum -c SHA256SUMS`. The baseline is
`compiled41-fleet` (manifest sha256
`6aa34bc558b7928430653f505ef17a1be08f0024ace8976f67c443b6c4fb0c42`),
archived at Git revision `247535ff733d9e459fdc459c851f9494959c57f5`,
`Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave43/DensityTwo/compiled41-fleet`.
For restoration of its 280 local source files, use the separate
`replay41-fleet` packet (manifest sha256
`530688d76a52d22e110c2ae830680519cafbb8405db50a4b18e433ad4d811124`).
Its pinned repository and supplemental sources are unchanged.

`DELTA.tsv` adds eight modules to that complete source set, including
the new terminal. It specifies the additional pinned Git paths and
exact bytes supplied here. Check each source SHA256, place it at
`Module.lean` in the restored flat project, and build in the topological
order of `PROJECT_CLOSURE.tsv` on top of the original pinned Mathlib.
The 280 reused source/cache rows match byte-for-byte; the baseline
footnotes about SplitRaw26 and Plateau still apply. Source reconstruction
at the pinned Git revisions was checked locally; the listed cache digests
are provenance and not required to match a future rebuild bitwise.
