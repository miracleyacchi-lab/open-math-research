# Local reproduction (MSYS2 UCRT64)
Extract into a new directory outside existing repositories. In the extracted directory:

    sha256sum -c SHA256SUMS
    python audit.py
    python global_check.py
    python small_cases.py

Python 3; NumPy needed for the full Jacobian checks. `audit.py` regenerates the included Lean candidate, so verify the manifest before running. `search_base.py` regenerates the core seeds if desired; the saved seeds are sufficient. `small_cases.py` uses saved integer factors. All ranks are exact finite-field arithmetic. No network or git needed. Inputs to the matrices are in the saved JSON files, not just log assertions.

Lean auxiliary module, in a separately configured existing project root with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53:

    lake env lean /absolute/path/to/extracted/ResearchVerification/Friedland/CrossCarry.lean

Check the five printed axiom lists against propext, Classical.choice, Quot.sound only. If finite decide exceeds limits, use explicit finite sums and norm_num with the saved inverse, not native_decide. This candidate was not compiled locally. The configured explicit leanchecker root command must be taken from the user's existing project; it was not fetched. After successful review, copy without overwriting existing modules and import once into ResearchVerification.lean. There is no official one-file submission: the geometry and original statement have not been formalized or fully proved. Do not submit this as the original conjecture. No GitHub changes made in this run.
