# Offline auxiliary verification on MSYS2 UCRT64

The original problem ID is unchanged: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.

This archive is **not** an official one-file solution. Do not submit `PacketGapArithmetic.lean` as H2. It formalizes arithmetic ingredients only and has not been compiled. No GitHub communication is required for the commands here. Use the already installed, pinned Lean/Mathlib workspace; do not fetch dependencies or update the toolchain during this check.

1. Extract the archive into a new directory (e.g. `/c/m/erdos1052_pure_half_gap_20261203`). In UCRT64:

```bash
cd /c/m/erdos1052_pure_half_gap_20261203
sha256sum -c SHA256SUMS
PYTHON=python bash RUN.sh
```

2. From your existing FormalConjectures workspace containing `lakefile.lean` or `lakefile.toml`, `lean-toolchain` and `lake-manifest.json`, inspect the local version without changing it:

```bash
pwd
cat lean-toolchain
lake env lean --version
```

Known prior parent blob: `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`; target blob: `b4cacd7f1dd8fc29de375938c713eb77fdb3a623`; prior integrated commit `2e097d213e8b7e4447bcde38f84bdfc2da48dc40`; reported mathlib v4.33.1 manifest revision `0df444a360eaa60ab8c11dca51a86af692955474`. The exact current checker/version is not in the local research archive. Check the existing pinned workspace and previously successful official verifier; do not invent a checker invocation or substitute a weaker goal. If dependencies are missing, stop the offline Lean check and retain its log.

3. From that workspace, copy the candidate into an untracked, fresh temporary local filename (or use the absolute path directly, since it imports Mathlib only). The following does not modify existing source files:

```bash
P=/c/m/erdos1052_pure_half_gap_20261203
lake env lean "$P/PacketGapArithmetic.lean" > "$P/lean-local.log" 2>&1
rc=$?
printf 'LEAN_EXIT_CODE=%s\n' "$rc"
cat "$P/lean-local.log"
```

Only if exit code is zero **and** all six requested axiom reports appear with no unexpected axioms (expected allowed standard axioms at most `propext`, `Classical.choice`, `Quot.sound`) should those auxiliary declarations be considered locally accepted. Any failure is evidence to retain, not a reason to change the theorem statement. Arithmetic checks using Python are independent of this outcome. No claim is made that the official checker accepts this file. For a future official one-file submission, first formalize the forest/coverage lemmas and integrate with the exact parent target; check the original type and all assumptions before running the existing official checker. The present H2 is unproved, so there is no honest submission-ready solution file to create.
