# Reproduction, UCRT64
Extract this archive to a new directory outside existing worktrees. Then

    sha256sum -c SHA256SUMS
    python verify.py
    python global_check.py

Python 3 and NumPy required; exact modular arithmetic, deterministic seeds. The two smaller original Jacobian checks are independent of the polynomial models. Earlier version optionally replay with `python verify_v1.py` and `python global_v1.py` (the latter imports matching earlier source). The earlier failed log records an overflow bug fixed in the final source; the larger expanded sampling attempt exceeded the tool time limit. The declared final sample is intentionally smaller. `verify.py` counts bounded formats and actual H3 plateau cases; those are not the proof of the unbounded theorem.

Lean candidate: use an existing configured local project pinned to Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. In the configured project root:

    lean --version
    lake env lean /absolute/path/to/extracted/ResearchVerification/Friedland/OverlapFactorCarry.lean

Check the five printed axiom lists against propext, Classical.choice, Quot.sound only. This module is uncompiled locally; if the `linear_combination` invocation differs in the pinned mathlib, expand the ring identity and rewrite with the zero relation. The module proves only auxiliary algebra and arithmetic, not the geometric theorem or exact target. No official checker command was run; use the project's existing explicit leanchecker root procedure only after a successful review and compilation. Do not submit this module as OMA.solution. If later incorporating it, add a uniquely named module and import in ResearchVerification.lean without overwriting existing files. No network operation required for reproduction; no git operation performed. The exact target and R3.H3 were checked from the public problem site, but the pinned Lean types are not compiled here.
