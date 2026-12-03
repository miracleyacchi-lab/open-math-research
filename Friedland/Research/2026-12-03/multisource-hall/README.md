# Multi-source Hall regularity (2026-12-03 JST)

This archive contains a paper proof of a sufficient multi-source tangent rank construction, not a full proof of Friedland's conjecture or an accepted Lean submission.

* `THEOREM.md` states and proves the precise local and global sufficient conditions, a full unbounded family, and the limits.
* `verify.py` reproduces 12 actual finite-field local witnesses (NumPy, SciPy).
* `global.py` reproduces the three completed full projected first-variation certificates (NumPy, SciPy, Numba). `--large-recheck` also tries the large GF(1013) case previously stopped by the time limit. `global_partial.log` is the unchanged prefix from that original run, including all three completed cases. The default selection was adjusted afterward to avoid requiring the uncompleted recheck. `global.log` is the same completed prefix; no final four-case success is claimed. The exact arithmetic code does not rely on the timeout case.
* `scan.py` reproduces 14,185 filtered perfect-format checks and the 10,001 family arithmetic tests. This is not direct Jacobian evaluation in every case.
* `MultiSourceHall.lean` is an uncompiled helper candidate, not an official solution. `check_lean.sh` runs the helper and axiom diagnostics with an existing pinned local project. `lean-status.log` records the lack of lean/lake here.

After extracting, run locally:

    python verify.py
    python scan.py
    python global.py
    # Optional in an existing MSYS2 UCRT64 Lean project, with dependencies already present:
    bash check_lean.sh ~/open-math-agents

No GitHub operations attempted or required by these scripts. The source of the exact current parent declaration and dependency pins is not available locally, so no one-file final official submission was produced. Neither the helper compilation nor the official checker was run here. Do not describe the helper as kernel accepted.
