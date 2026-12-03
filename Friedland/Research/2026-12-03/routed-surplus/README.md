# Friedland continuation: routed non-gauge surplus

Read THEOREM.md for the general mathematical results, explicit hypotheses, and the closed-cluster limitation. The original conjecture is NOT solved. No GitHub operations.

- `verify.py` + `base.py`: reproducible modular computations (NumPy, SciPy, Numba); `python verify.py`.
- `literal.py`: actual original-Jacobian checks and saved factor arrays; `python literal.py`.
- `replay.py`: rechecks the two saved NPZ witnesses without random sampling; `python replay.py`.
- `arithmetic.py`: integer checks of family and closed-cluster obstruction.
- `RoutedSurplus.lean`: **uncompiled helper candidates**, not an official solution. The `#print axioms` statements are diagnostics, not official submission code.
- `check_lean.sh`: execute from an already installed/pinned Mathlib project root (e.g. in UCRT64, `cd ~/open-math-agents` if that is your actual Lean project; `bash /path/to/friedland-routed-surplus-20261203/check_lean.sh`). Requires local Lean/mathlib. It does not fetch or submit anything.
- `SHA256SUMS`: checksums of the delivered files, not a record of official checker acceptance.

Completed logs and the first aborted literal attempt are retained. The mathematical proofs are not deduced from the finite regressions.
