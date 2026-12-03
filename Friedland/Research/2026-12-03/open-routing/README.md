# Friedland: open receiver-wise routing (2026-12-03)

Read THEOREM.md for the complete mathematical arguments and limitations. This is not an official Left to Solve submission and does not prove the full conjecture.

Reproduce in this directory with Python 3, NumPy and SciPy (base.py imports scipy.optimize):

```sh
python verify.py
python verify.py --global
python replay.py
python arithmetic.py
sha256sum -c SHA256SUMS
```

The global run writes NPZ factor witnesses; the bundled NPZ files are from the recorded execution. Re-running the verification rewrites them; check the shipped hashes first. `literal_*.npz` contains actual factors for full rank. `witness_*.npz` contains base/perturbation factors for the projected derivative certificate. The source files include a copied base.py from the preceding routed-surplus package, for exact modular arithmetic. 

Lean candidate `OpenRouting.lean` has nine helper declarations. To try compiling in MSYS2 UCRT64, extract this directory outside your existing repository, enter the existing pinned Lean/mathlib project root, and run `bash /path/to/extracted/check_lean.sh`. This script checks for lake and a local lean-toolchain, uses `lake env lean`, and does not run git/fetch/push or update dependencies intentionally. The existing local project/toolchain must be available. No official parent theorem or checker success is claimed. The submitted main proof is still missing; do not post the helper file as a solution.

No GitHub communication. No new online literature review. Prior mathematical sources are specified in THEOREM.md. No Lean environment available here.
