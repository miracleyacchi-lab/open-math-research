# Offline auxiliary Lean and arithmetic verification

This is NOT a submitted or submission-ready H2 solution. The unchanged official ID and path are in `target_from_log.txt`. The known mathlib manifest revision from previous user verification is `0df444a360eaa60ab8c11dca51a86af692955474` (reported mathlib v4.33.1). The exact current `lean-toolchain` and checker script must be read from your already installed pinned workspace; no version upgrade, fetch, pull, push, API, or PR operation is required or suggested here.

Extract to a fresh short directory, for example `/c/m/e1052nest`, without overwriting your working tree. In MSYS2 UCRT64:

```bash
cd /c/m/e1052nest
sha256sum -c SHA256SUMS
PYTHON=python bash RUN.sh
```

From the already configured FormalConjectures directory containing `lakefile.lean` (or `lakefile.toml`), `lean-toolchain` and `lake-manifest.json`, inspect installed versions without changing them. If the pinned toolchain/dependencies are absent, stop rather than fetch them for this offline check. If present:

```bash
cat lean-toolchain
lake env lean --version
P=/c/m/e1052nest
lake env lean "$P/NestedDivisibilityArithmetic.lean" > "$P/lean-local.log" 2>&1
rc=$?
printf 'LEAN_EXIT_CODE=%s\n' "$rc"
cat "$P/lean-local.log"
```

Only count auxiliary acceptance if exit code is zero and all five `#print axioms` results appear and contain no unexpected axioms beyond the standard allowed `propext`, `Classical.choice`, `Quot.sound`. Retain the complete log even on failure. No extra proof assumptions may be inserted to make a failing declaration compile. The current file imports `Mathlib` only; it does not import or change the official parent and does not claim to prove the full forest or external logarithmic-form lemmas. Before any future official one-file submission, compare the actual parent H2 type against the saved reconstruction, formalize and connect the mathematical proof, and use the existing pinned official checker (its exact invocation was not recovered in this run). No official checker acceptance or remote update is claimed.
