# Dependencies and replay

Base: `587e4d47fd9abe3f79caf4efb25ed69915b981c9`. With the same Lean and Mathlib pins, compile direct imports from that base before checking new modules. The regular Mathlib imports are not duplicated.

| New group | Direct imports saved at the base |
|---|---|
| REP | `2026-12-17/PaperProofFromH3-CutsAndMotion/Early/BoundarySymmetryBridge139.lean` |
| Plain | `2026-12-17/PaperProofFromH3-OutsideSparkAndEvaluation/SmallWide/NearScan134.lean` |
| Core | `2026-12-18/PaperProofFromH3-Row4Only/Checked/SmallWideCoreCotangent149.lean`; `2026-12-16/paper/LeanLowMemory/ModularLift.lean` |

Routes and exact bounds: `2026-12-18/PaperProofFromH3-Row4Certificates/Dispatch/`. This packet targets only `smallWide`, not general contact branches.

For each checked Lean module, put the compiled immediate imports and Mathlib on `LEAN_PATH`, in dependency order. Run `lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean`, then `leanchecker -v MODULE`, with the directory containing the output on `LEAN_PATH`. The adjacent receipts record the measurements; where only one log is present it contains both exit codes. The Lean proof relies on no Python execution. Python replay and generators serve only to reconstruct source data.

Recommended order: REP alone; Plain bridge before any plain pilot; Core Data before ChartData and Rank; Rows and Chart require ChartData; any Ordered adapter requires Rank. The `Replay/` programs are not Lean modules.
