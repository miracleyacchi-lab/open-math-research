# Reproduction (offline; no GitHub operations)
From extracted package directory with Python+NumPy and optionally g++ (UCRT64):

    sha256sum -c SHA256SUMS
    python audit.py
    python audit.py --scan
    python coverage.py
    python planner.py
    python exact_planner_audit.py
    python global_audit.py

`audit.py --scan` verifies root coincidences by exact exponent-pair arithmetic, not floating point. `audit.py` verifies both root-model rank and actual two-sided normal equations at nonzero eps against the full original normal systems; it checks the entire weighted coefficient matrix for size <=650 in the root-model stage, and all weighted normal ranks in the actual stage. `exact_planner_audit.py` covers tighter path budgets. `coverage.py` and `planner.py` count sufficient-condition applicability only. `previous.py`, `previous_global.py`, and `previous_coverage.py` are unchanged dependencies copied from the preceding archive (the latter filename changed). They use modular integer arithmetic. At the tested dimensions int64 intermediate matrix sums are bounded far below 2^63. `global_audit.py` compiles the included C++ rank routine as a local shared library, validates it against Python on 48 random rank-deficient matrices, then verifies global Gale ranks and the full Jacobian for the 9x9x28 case. For Windows the script builds a DLL; if g++ is unavailable, `python global_audit.py --slow` uses NumPy only, possibly much slower. The initial slow full global check timed out, so only global_fast.log contains completed global results. No compiled binary included in the archive. All other source/logs remain unchanged by extraction.

Lean candidate only. Required toolchain: Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 (as specified by user, not freshly verified locally). From an already installed and pinned project root, with a separate extracted directory:

    lean --version
    lake env lean /absolute/path/to/extracted/ResearchVerification/Friedland/DoubleMarkPath.lean

Inspect all six printed axiom sets; only propext, Classical.choice, Quot.sound allowed. Local executable attempts all failed with exit 127. This module proves only scalar/arithmetical support for PROOF.md, not the geometric theorem or original conjecture. If compilation succeeds, still run the actual leanchecker root and official checks according to the pinned project's saved rules (not retrieved this run). Do not infer formal acceptance from this command. No official solution file produced. If later integrating, copy only the verified candidate module and add `import ResearchVerification.Friedland.DoubleMarkPath` to the existing ResearchVerification.lean after reviewing for conflicts; no remote changes made here.
