# Verification

Lean 4.33.1, mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
Build each module with `lean -j1 -M2300 -DwarningAsError=true -o <module>.olean <module>.lean`,
then `leanchecker -v <module>`. Put the staged source/output directory
and pinned mathlib and package build directories on LEAN_PATH. Validate
the published text and logs with `sha256sum -c SHA256SUMS`.

1. Build Wave101 dependencies in order: ThirdCriticalDeficit101,
   ThirdNegativeWidthArithmetic101, ThirdNegativeCriticalWidth101,
   ThirdCanonicalCriticalBand101, ThirdGapCheckedGates101. Then
   ThirdFourOwnerWidth101, ThirdRouteComplete101, ThirdRouteElimLiteral101.
2. Build ThirdConsecutivePackets102, ThirdShiftRoute102. Resolve the
   existing EarlyPhysicalPacketPlanCore96 import from Wave96. To replay
   without restoring the historical transitive source tree, copy the
   original file to the replay directory and replace its first import
   with `import Mathlib.Logic.Equiv.Fin.Basic`. This is the only change
   used for this wave's compile; the structure declaration and its field
   types are identical. The tracked Wave96 file is not modified.
   Build that module, then ThirdShiftPhysicalPlan102 and ThirdCyclicShiftPlan102.
3. Build ThirdFourSignedDelivery102, ThirdFourExactTrigger102 and ThirdShiftCapacity102.
   The checked axiom sets are subsets of propext, Classical.choice,
   Quot.sound. Replay checks the selected module against imported declarations;
   it is not the Left to Solve checker.
