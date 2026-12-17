# Replay

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
For individual new modules, compile with `lean -j1 -M3350 -DwarningAsError=true
-o MOD.olean MOD.lean`, then `leanchecker -v MOD` and check its axiom list.
Add mathlib package build libraries and the selected archive module directories
to LEAN_PATH. Do not compile concurrent large modules; the measured guard
uses MemAvailable at least 4,450,000 KiB. Verify `sha256sum -c SHA256SUMS`.

- **Geometry closure**: see Recovery/PROVENANCE.json, ORDER and EXTERNAL.
  The pinned Git source hashes resolve the exact modules. If replaying
  Wave102 prerequisites, prefer the original EarlyPhysicalPacketPlanCore96
  from that recovered closure; the previous import-pruned copy has the
  same declaration body. The root exact target is the paper/Lean version.
- **DirectFour**: Wave102 and Wave102Addendum arithmetic, then
  ThirdFourCyclicLabels102, ThirdFourNaturalOwners102,
  ThirdFourActualCapacity103 and ThirdFourGridAssembly103.
- **Five**: use the Split26 sources listed in Wave102Addendum
  Finite/pinned-dependencies.tsv. Build ThirdFiveInitialRoutes103 before
  ThirdFiveInitial103 and ThirdFourFiveSmallRoutes103 before
  ThirdFourFiveSmall103. The compiled tests use typed routes from the
  pinned engine at `2026-12-16/paper/LeanWave27/Results/Low/SplitGenerator/engine.cpp`.
  The next layers are ThirdShortThreePackets103, ThirdShortShiftPlan103,
  ThirdFiveActualCapacity103, ThirdFiveGridAssembly103 and the three
  ThirdActualWidth list/injectivity modules. Do not jointly import
  ThirdFourWord102 and the duplicate width lemma module
  ThirdFourSmallThreshold102; the main route needs only Word102.
- **Portable**: apply portable-changes.diff to the two original pinned
  source files in a clean copy, exclude KernelBool.lean, and replay
  the actual terminal graph. See build-progress.log and kernel receipts.
- **Pointwise**: build the Wave102Addendum mask checker and soundness
  module followed by ExactHall103, CyclicInputs103, NumericTransport103.
  The previous verified chunk count is 347, not 352 (the final chunk has 27).

Terminal: with the recovered original geometry imports, replay
ThirdFourGrid103; for the relaxed-width a=5 route replay
ThirdActualWidthDistinct103, ThirdActualWidthInjective103,
ThirdActualWidthLists103, ThirdActualWidthCompletion103,
ThirdCanonicalActualPacketWidth103, ThirdFiveDirectGrid103, then
ThirdDirectFourUnified103. Put the unified imports on one LEAN_PATH.
Recovery/replay_pinned.sh provides a path-parameterized rebuild.
