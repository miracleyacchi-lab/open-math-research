# Joint Hessian research package (partial)

No GitHub communication. `THEOREM.md` proves the stated characteristic-zero joint and three-block Hessian incidence bounds; it does not prove the whole Friedland conjecture. `verify.py` runs the exact arithmetic scan and witnesses (NumPy, Numba); `rank_helpers.py` is the previous exact modular elimination implementation; `witnesses.npz` stores the actual integer factors for replay.

- `python verify.py` reproduces the scan and witness checks.
- `python verify.py replay` verifies the saved factors independently of random generation.
- `bash /path/to/check_lean.sh` from an existing Mathlib project in MSYS2 UCRT64 checks the auxiliary Lean source; missing lake was observed here (exit 127). The source is not an official submission, and the geometric arguments have not been formalized.

No extrapolation from finite tests; the proofs and verification limitations are in THEOREM.md. All outputs listed in SHA256SUMS can be checked with `sha256sum -c SHA256SUMS`.
