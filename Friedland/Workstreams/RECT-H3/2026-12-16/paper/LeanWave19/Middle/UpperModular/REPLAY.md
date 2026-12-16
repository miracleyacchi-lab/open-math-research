# EXCEPTIONAL_COLUMNS §4: shared determinant open

Compile UpperColumnModularOpen.lean with Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and prior verified ContactColumns/ModularLift on LEAN_PATH. Standard axioms only.

The rectangular injective rank test over a prime field lifts to characteristic zero by the rectangular transpose plus the prior modular right inverse theorem. Any family of integral polynomial charts with separately witnessed matrices then yields a single simultaneous principal determinant open, without requiring the separately witnessed parameter values to agree. The lemma is stated for the actual uneliminated dimensions: there is no assumption that a nullspace basis or a rank deficiency is preserved by lifting. This directly supplies the applicable finite-family open-set bridge, not the individual LOWER34 matrix checks or any newly verified GridSpan instance.
