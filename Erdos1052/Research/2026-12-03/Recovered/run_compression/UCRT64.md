# Non-destructive offline reproduction (MSYS2 UCRT64)

Extract to a NEW directory, e.g. `/c/m/e1052_run_compression_20261203`, not over the existing repository.

```bash
P=/c/m/e1052_run_compression_20261203
cd "$P"
sha256sum -c SHA256SUMS
bash RUN.sh
```

Python 3.10+ standard library. This only checks arithmetic regressions; it is not a formal proof.

For the auxiliary Lean candidate, use the already pinned local FormalConjectures workspace and its already installed toolchain/cache. From that workspace (not from the archive):

```bash
P=/c/m/e1052_run_compression_20261203
cat lean-toolchain
elan toolchain list
# Continue only if the matching toolchain and dependencies are installed locally.
lake env lean --version
lake env lean "$P/RunCompressionArithmetic.lean" > "$P/lean-local.log" 2>&1
rc=$?
printf 'LEAN_EXIT_CODE=%s\n' "$rc"
cat "$P/lean-local.log"
```

Historical mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` (reported v4.33.1); parent blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`. Compare the actual local manifest and toolchain before running. Do not install packages, run lake update, fetch/push, or contact GitHub as part of this check. Require exit code zero and all seven `#print axioms` reports, with only permitted standard axioms if applicable (`propext`, `Classical.choice`, `Quot.sound`). The tactic scripts have not been tested on the pinned environment; preserve any errors, then repair proofs without changing statements.

The official path from saved logs is `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.lean`; the historical parent is `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean`. The recovered displayed type is in `target_from_log.txt`. Neither authentic source nor the exact checker revision is mounted here. Do NOT submit this auxiliary file as the official H2 proof or overwrite the original. A completed one-file proof must establish the missing uniformity (or another unconditional argument), check the exact parent type, and integrate the actual proof dependencies. This archive contains no official submission and no claimed kernel acceptance.
