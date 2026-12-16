# Verified this wave: genuine overlapping paired block

These four modules were all compiled on Lean 4.33.1 / mathlib
0df444a360eaa60ab8c11dca51a86af692955474, with -j1 -M3072 and
warningAsError. Direct imports:
- SwapIso: SwapChart, SwitchLinear, Mathlib.LinearAlgebra.FiniteDimensional.Basic.
- SwapModel: SwapIso, FourBuild.
- ReadProbes: SwapModel, DoubleReadout.
- OverlapWitness: ReadProbes, GaleCells.

SwapIso verifies common square coefficient coordinates and agreement off
the exclusive mark. SwapModel verifies that those coordinates encode the
literal old-core equations, including all omitted-row readouts.
ReadProbes realizes both auxiliary functionals in one appended row.

OverlapWitness.actual_overlap certifies GaleDirect on
(Fin 2 × Stamps x y) ⊕ Unit. The m-1 ordinary positions of each receiver
refer to the same points but have independent unknown forms, both
exclusive labels differ, and there is only one pivot form in both sums.
The theorem is a genuine overlapping two-relation specialization, not
only an abstract coefficient statement. Its axiom audit is exactly
propext, Classical.choice, Quot.sound.

This does not yet verify the disjoint witness or add any official H3
formats. The common-open pivot ranks and disjoint transfer remain open;
RESUME.md describes the exact remaining steps.
