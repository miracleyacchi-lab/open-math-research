# Tensor 7×8×8: Debugging only

This archive supplements the already-received full Lean proof. It contains two ALTERNATIVE files; do NOT submit these directly.

1. `TensorSevenEight_StructuralSmoke.lean` is a diagnostic smoke test. It intentionally replaces only the 2 computational certificates by `sorry` to identify any structural Lean elaboration errors. Passing it does NOT establish the theorem; `sorryAx` is expected. Run ONLY after the ongoing check has finished:

   cd ~/open-math-agents
   cp "$HOME/Downloads/TensorSevenEight_StructuralSmoke.lean" .oma/formal-conjectures/
   (cd .oma/formal-conjectures && lake env lean TensorSevenEight_StructuralSmoke.lean)

2. `TensorSevenEight_FinCasesAlternative.lean` is a complete proof candidate with no `sorry`, identical to the original fixed proof except that the two big `decide +kernel` certificates are split by 448 `Fin` cases. If the official proof fails with a resource/time limit, use it in the actual `proofs/...R1.H1.lean` path (BACK UP the original) and run `bash tools/oma.sh check "$ID.R1.H1"` again. It is NOT Lean-verified at the time of packaging.

Never submit the smoke test. The full kernel check must print ACCEPTED with only allowed axioms.
