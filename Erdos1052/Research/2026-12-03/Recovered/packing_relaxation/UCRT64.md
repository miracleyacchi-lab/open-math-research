# Offline reproduction (MSYS2 UCRT64)

1. Extract this archive outside the existing repository. No fetch, push, PR, lease operation or remote checker is required by these instructions. From the extracted folder run `sha256sum -c SHA256SUMS` and `bash RUN.sh` (Python standard library only). The two source-interval scripts do not construct actual high prime suppliers or unitary perfect numbers.
2. The Lean candidate is NOT a full H2 submission. To check it without replacing any project files, use the existing pinned local FormalConjectures Lake project, with its already installed toolchain and dependencies. Read its `lean-toolchain`, `lake-manifest.json`, and local checker source before any formal submission. Historical mathlib manifest revision: `0df444a360eaa60ab8c11dca51a86af692955474` (reported v4.33.1); do not upgrade it for this task. Exact current pin/checker version could not be independently recovered here.

From the existing local Lake project (use a path with forward slashes, e.g. `/c/Users/.../Downloads/...`):

```bash
set -o pipefail
P='/c/path/to/extracted/e1052_packing_certificate_20261203/PackingArithmetic.lean'
cat lean-toolchain
lake env lean --version
lake env lean "$P" 2>&1 | tee /tmp/e1052-packing-lean.log
status=${PIPESTATUS[0]}
printf 'LEAN_EXIT_CODE=%s\n' "$status"
```

Proceed with audit only if status is 0. Inspect every one of the 21 `#print axioms` reports; accept only the standard allowed axioms (e.g. `propext`, `Classical.choice`, `Quot.sound`) and no missing report. Do not claim that successful auxiliary arithmetic compilation proves the coverage theorem or H2. The exact theorem signature and one-file official checker must still be compared against the local parent before submitting a future complete proof. Current target path and reconstructed type are in `target_from_log.txt`. If the environment lacks dependencies, do not perform a network install as part of these instructions; retain the diagnostic log. If a tactic name or lemma signature differs, modify only the auxiliary candidate in a new local copy and rerun. No original worktree changes are necessary.
