# Reproduction (offline; no GitHub operations)
Run in the extracted package directory (MSYS2 UCRT64 or Python environment with NumPy installed):

    python audit.py
    python global_audit.py
    python coverage.py
    sha256sum -c SHA256SUMS

`audit_first.log` is a preserved failed finite search (small field, no successful actual chart for 8×16 within 30 trials). The final audit switches to larger primes for actual RS distinct-node checks. The full polynomial coefficient matrix is checked only if (2L+m)δ<=500. For the two larger global examples, check the exact Gale cluster ranks, not the full original Jacobian. No full-size direct Jacobian claimed there. `previous.py` and `previous_global.py` are locally copied dependencies from the previous archive (the latter import redirected to previous.py). All finite ranks use exact modular arithmetic, with products bounded below int64 overflow at the tested dimensions.

Lean: candidate only. Required toolchain according to user: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Use a separate unpacked directory, existing pinned project, no destructive git commands. From project root with installed dependencies:

    lean --version
    lake env lean /absolute/path/to/extracted/ResearchVerification/Friedland/RepeatedMarkCarry.lean

Inspect printed axioms; only propext, Classical.choice, Quot.sound allowed. Compilation and audit NOT run successfully here. `leanchecker` absent; exact official checker invocation must be obtained from saved official rules/environment; do not infer acceptance from this command. After reviewing, copy candidate module into ResearchVerification/Friedland and add import ResearchVerification.Friedland.RepeatedMarkCarry to existing ResearchVerification.lean non-destructively; not performed in this run. The file proves only elementary supporting statements, not the full geometric theorem. No official one-file solution created because the original target/R3.H3 remains unproved. Do not submit this candidate as the original theorem.
