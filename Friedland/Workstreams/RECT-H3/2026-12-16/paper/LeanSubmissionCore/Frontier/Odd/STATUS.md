# Checked moving-exclusive / pivot-coordinate infrastructure

Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, verified with one thread, memory cap 3072 MiB and warning-as-error. These are lemmas on the remaining paired-witness route, not additional format coverage.

* SwapBasis.lean imports FourRoute (wave 4). It preserves the anchor slots, includes the exclusive mark's two slots in the checked block, and swaps the exclusive into each of three columns of its own color while fixing the other marks.
* SwapChart.lean imports SwapBasis and FourChosen (wave 4). It proves that the three square coefficient checks are simultaneously injective in one actual chart. The augmented Cauchy open is witnessed separately for each test and then intersected. It is not a proof that the actual trilinear tangent map is already onto.
* SwitchLinear.lean imports Mathlib.LinearAlgebra.FiniteDimensional.Basic, Mathlib.LinearAlgebra.Pi, Mathlib.Data.Complex.Basic, and Mathlib.Tactic.FinCases. It proves the exact pivot-coordinate transfer and the dual probes for any three invertible maps agreeing on the ordinary labels.

Module replay order: SwapBasis, SwapChart, SwitchLinear (the last is independent of the first two). Log files use matching names ending in `-final.log`. The emitted theorems only depend on propext, Classical.choice, Quot.sound.

Still required: attach these checked coefficient maps and probes to the previously verified actual two-readout row, completing the overlapping two-relation witness; then establish the needed generic line dimensions and use the previous Kneser lemma to obtain disjoint receiver lists. The established odd-slack and near-axis branch boundaries are unchanged.
