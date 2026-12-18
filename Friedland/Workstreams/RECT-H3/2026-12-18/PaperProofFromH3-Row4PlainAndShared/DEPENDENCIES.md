# Pinned dependencies

- Base commit `4b3046b01fed7c7c0e167a9ff37b4002c4508997`.
- The plain selector and all plain-format modules reuse `PaperProofFromH3-Row4ActualRanks/Plain/{PlainGeometry151,PlainPilot151}.lean`; no existing Lean proof was edited.
- For the generated plain cases, run `python3 Replay/generate_six.py /path/to/checkout --out /path/to/work`. The previous packet pins the source replay. Run the Lean build and independent kernel checker in `Replay/case-order.txt` order, from each checked module's own source. The final aggregate, when present, imports the pilot and all six independently checked generated modules.
- Split valuation and label-kernel files depend on Mathlib only, except the optional pivot-split file which imports SplitKernel152. MARKED_ATLAS scalar minimization is standalone (Mathlib).
- For each listed Lean source: `lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean` and `leanchecker -v MODULE` with the matching pinned Mathlib and compiled predecessor modules on `LEAN_PATH`. Read all adjacent verification receipts; no external script is trusted by the Lean theorems.
- REP literal symmetry imports previously verified `2026-12-18/PaperProofFromH3-FieldAuditAndSections/Checked/SixOneCommonSurj140.lean` and `2026-12-17/PaperProofFromH3-CutsAndMotion/Early/RadoQuotient139.lean`. SeamMarkedLift152 only depends on Mathlib and is independent of the finite residuals.
- The reusable CORE_FANS chart opening imports `2026-12-16/paper/LeanWave29/Integration/Large/contact/KernelOrbit28.lean` and `2026-12-17/LeanWave108/FortyEightConormal/MixedContactConormal.lean`. This does not introduce the upper-axis-48 theorem as a hypothesis.
- `SmallWideCoreOrderedMatrix151.lean` uses `PaperProofFromH3-Row4Certificates/Checked/SmallWideCoreReduction149.lean` and the base paper's `LeanLowMemory/ModularLift.lean`.
- SeamThinPrimary152 imports SeamMarkedLift152. SeamDeficientConnection152 imports SeamMarkedLift152, SeamCauchy152 and SeamAmbient152.
- The chart and ordered-matrix files are companion lemmas; neither needs the in-progress diagonal instance. Feed independently checked group instances through the shared ordered matrix only after the real marked parameterization and quotient normalization are supplied.
