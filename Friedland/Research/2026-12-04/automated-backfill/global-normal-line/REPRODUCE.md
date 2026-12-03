# MSYS2 UCRT64: non-destructive reproduction
Extract into a new directory, not an existing repository. From that directory:

```
sha256sum -c SHA256SUMS
python pair_limit.py
python boundary.py
python replay.py
python experiment.py
```

Requires Python 3 and NumPy. `pair_limit.py` checks exact rational pivot conditions; `boundary.py` interpolates actual normal coefficients; `replay.py` reconstructs polynomial coefficient tensors, quotient kernels, and full Jacobians by independent modular elimination; `experiment.py` is the unsuccessful fixed-label Fourier test, not a proof of defect of the original conjecture. Its rank function is imported by the others. Recorded runs use GF(1009) and GF(1013). No network needed.

Lean: only if the existing local environment already contains Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, run from that checkout root (replace the path):

```
lake env lean /absolute/path/to/extracted/ResearchVerification/Friedland/GlobalNormalLine.lean
```

Inspect the three `#print axioms` results, allowed only `propext`, `Classical.choice`, `Quot.sound`. No compiler in this run, and the module is an unverified auxiliary candidate, not the original theorem. After successful review only, it may be copied into the corresponding `ResearchVerification/Friedland/` path and imported once in `ResearchVerification.lean`. Use the existing repository's configured explicit leanchecker root and build/axiom checks; exact checker command has not been reverified during GitHub pause. No submission or remote action has been done. The official one-file submission must wait for proof of the full exact target; do not substitute the arithmetic module.
