# Friedland: all-order pencil chains, 2026-12-03

- `THEOREM.md`: mathematical proof of the exact all-order leading-coefficient and rank criterion, local-degree budget, quadratic companion reduction, and actual arbitrary-order boundary paths. The original conjecture is NOT solved. Wong/local Smith methods are classical; no priority claim.
- `verify.py`: exact modular verification. Offline, requires Python, NumPy, Numba, SymPy; no external downloads made. Run each mode from this directory: `python verify.py small`, `python verify.py boundary`, `python verify.py grouped`, `python verify.py quadratic`. Use `OPENBLAS_NUM_THREADS=1` if desired. `small.log`, `boundary.log`, `grouped.log`, `quadratic.log` are the actual outputs from this run.
- `PencilChain.lean`: helper candidate, not submission proof. `check_lean.sh` must be run from an existing compatible Mathlib project in MSYS2 UCRT64. `lean.log` explicitly records missing lake and exit 127. No verified Lean acceptance.
- `SHA256SUMS`: archive manifest. Verify with `sha256sum -c SHA256SUMS`.

No GitHub API or git operation. The original problem statement/official dependencies were not freshly retrieved. The next general proof obligation is to prove that the stable leading kernel for an actual generic all-factor line vanishes at the expected rank (excluding the known exceptions); an exact recursive characterization does not itself prove vanishing.
