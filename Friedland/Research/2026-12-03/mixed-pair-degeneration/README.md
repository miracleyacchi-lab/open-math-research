# Mixed-pair degeneration — reproducibility package

See THEOREM.md for the precise sufficient conditions, mathematical proof and full parity band application. These results do not constitute a proof of the unrestricted conjecture. No GitHub operations were performed.

Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0, Numba 0.65.1 were used. With those dependencies available, run from this directory:

```bash
python arithmetic.py
python verify.py --mode limits
python verify.py --mode global
python replay.py
sha256sum -c SHA256SUMS
```

The last verification of checksums should be performed before regenerating outputs. The NPZ files preserve actual coefficients for independent replay. The logs record the completed runs. The two primes are 1009 and 1013. The independent projected replay rebuilds the actual left and right nullspaces; it does not rely on the planned routing or cross-relation basis.

`MixedPairDegeneration.lean` contains uncompiled helper candidates, not the formal proof of the main theorem. From an existing compatible Mathlib project, `bash /path/to/check_lean.sh` attempts verification without fetching a repository. It is also possible to run `lake env lean /path/to/MixedPairDegeneration.lean`. The current environment returned exit 127 because lake is unavailable; no Lean kernel acceptance or official submission is claimed.
