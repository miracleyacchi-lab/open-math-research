# Research continuation: non-gauge surplus

Read THEOREM.md for proofs, assumptions, and limitations. This is not a full solution of Friedland's conjecture.

- `verify.py` verifies the three-space exact split formula and the pair-source construction.
- `general.py` verifies the arbitrary-size multi-source theorem.
- `base.py` is the earlier modular verification dependency.
- The two `.log` files are actual completed runs.
- `NonGaugeTransfer.lean` is an uncompiled algebraic helper candidate, not a complete formal proof.
- `check_lean.sh` is a local check command for an existing Lean/Mathlib environment; no network action is performed by this script.

Python: install/use NumPy and SciPy in a local environment. Run `python verify.py` and `python general.py`. These tests use exact integer modular arithmetic with primes 1009 and 1013. They do not prove universal statements.
