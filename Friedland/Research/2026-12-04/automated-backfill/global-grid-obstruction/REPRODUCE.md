# Safe local reproduction (MSYS2 UCRT64)
Extract this ZIP to a new directory, not into an existing checkout. Verify `sha256sum -c SHA256SUMS`. Use Python 3 with NumPy; the modular operations are integer-only (primes 1009/1013), and `random.Random` seeds are recorded in the results/logs.

```
python audit.py
python arithmetic.py
python transfer.py
python replay.py
python slack_one.py
python slack_replay.py
```

The first scripts reproduce the full completed tests in this archive. `slack_one.py` defaults to the 14 completed second-run tests. Optional `python slack_one.py --extended` tries additional large cases, which were interrupted in the original environment; it writes results incrementally. `slack_one.log` is from an earlier revision using the coefficient-existence check; `slack_one2.log` is from the revised explicit-perturbation test. Do not interpret an incomplete run as a proof or a failure of the original conjecture. Some dense tests may take substantial time. The `replay.py` and `slack_replay.py` scripts independently generate tangent columns and use transposed exact elimination.

For Lean, if your existing checkout has already prepared Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, from its root run `lake env lean /absolute/path/to/ResearchVerification/Friedland/GridBudgetObstruction.lean` (replace with the extracted file's real path). Inspect the five `#print axioms` outputs. Only propext, Classical.choice, Quot.sound are permitted. After review, the module can be placed at `ResearchVerification/Friedland/GridBudgetObstruction.lean`, with one import in `ResearchVerification.lean`; do not overwrite existing files or force changes. Run `lake build --wfail` and the repository's explicit checker-root command if already configured. Exact repository checker commands are not reverified during GitHub pause. No actual compile, kernel checker or axiom audit was possible locally (lean_environment.log, exit 127). Arithmetic module is NOT the official one-file proof. No GitHub operations are needed for reproduction.

Original problem source: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical and Formal Conjectures documentation (see PROOF.md). No new submission file for the full problem is included, as a complete proof does not exist here.
