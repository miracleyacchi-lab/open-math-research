# Six-row one-unit seam, paper §§1–2: checked Lean subproofs

Source: `460ee1606f18e241b197b20950df43c90e6314b1`,
`Friedland/Workstreams/RECT-H3/2026-12-16/core-seam-and-repeated-eigenslot/SIX_ONE.md`.
This is on the original proof path for the long branch `a=6`, `b≥27`,
`E=2b+1`. No unchanged verified file or existing theorem was rebuilt.

| Module | Verified conclusion |
|---|---|
| SixOneAllocation131 | Literal `deficit 6 b c` yields exactly the two widths `2b+5` and `2b+6`. Six actual cyclic group allocations (in the paper's orientation) have the stated total `E` and `expected`, donor residuals, packet division, and every receiver budget. Only three width residues and six positions are split, never individual widths or format-specific ranks. |
| SixOneCommonRow131 | For two actual projected linear maps with a common first row, each omitted-mark proportionality test is equivalent to the same common linear kernel; an explicit equivalence removes/restores the omitted coefficient. |
| SixOneSmallCluster131 | For the even receiver's two/three-label packet, the paper's linear-velocity divided differences and ordinary products at one concrete projected middle/third coordinate configuration imply that all (2p) scalar coefficients vanish. Nonzero-entry sum-zero weights are exhibited for (p=2,3). |

The receiver coefficient proof is in the *projected* middle/third coordinates.
It neither claims those data automatically arise from one set of genuine raw
marks nor silently equates a local budget with a rank. Remaining SIX_ONE §2
dependencies include the simultaneous full-pivot opens and kernel-dimension
construction, separation by slope collision in actual row differences, the
odd recipient cubic-root rank test, freedom of ordered bases for completion
of ordinary rows, and intersection of genuine common-family rank opens
followed by reversing limits and bounded-grid interpolation. There is no
`GridSpan` claim or substitution for the archived mathematical proof.

The provided replay harness uses the pinned Lean/Mathlib cache and an existing
`Target.olean`; point `LEAN_PATH` to equivalent verified inputs when replaying
elsewhere. Execute `bash run.sh SixOneAllocation131 SixOneCommonRow131 SixOneSmallCluster131`.
Each process runs at one thread with strict warnings and independent replay,
guarded by the shared lock and a fresh 4,450,000 KiB available-memory test.
Each module's separate `.stats` records actual run times and peak RSS.
