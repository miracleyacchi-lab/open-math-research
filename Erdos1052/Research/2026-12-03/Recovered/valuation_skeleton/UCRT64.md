# Offline UCRT64 check — auxiliary file only

Extract into a new directory (do not overwrite the current repository). In MSYS2 UCRT64, adjust the extraction path:

```bash
P=/c/m/e1052_valuation_skeleton_20261203
cd "$P"
sha256sum -c SHA256SUMS
PYTHON=python bash RUN.sh
```

The two Python checks require only the standard library, with no network access. Their successful output is not a Lean result.

If the previous pinned FormalConjectures workspace and dependencies are already cached, run the following **from that workspace**:

```bash
P=/c/m/e1052_valuation_skeleton_20261203
cat lean-toolchain
elan toolchain list
# Only continue if the required toolchain and dependencies are already installed.
lake env lean --version
lake env lean "$P/ValuationSkeletonArithmetic.lean" > "$P/lean-local.log" 2>&1
rc=$?
printf 'LEAN_EXIT_CODE=%s\n' "$rc"
cat "$P/lean-local.log"
```

Historical mathlib manifest rev `0df444a360eaa60ab8c11dca51a86af692955474` (reported v4.33.1); parent blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`. Compare the local actual toolchain and manifest with the historical pinned setup. Do not run `lake update`, install toolchains, or use remote Git commands for this check. The candidate uses `omega`, `linarith`, elementary list recursion and Nat multiplication. Compatibility was not tested in the current runtime. If any theorem fails, retain the exact error and correct its proof without weakening the statement. Require exit code zero, all five axiom reports, and only allowed standard axioms (`propext`, `Classical.choice`, `Quot.sound` as applicable). No acceptance is claimed before checking.

This file formalizes selected arithmetic steps only. Full forest recursion, source-order connection, and the original H2 integration are incomplete. The official checker version and authentic parent source are not locally available here; the reconstructed target is in `target_from_log.txt`. Do not copy this auxiliary file into `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.lean` or submit it as a solution. A one-file official proof can only be produced after the remaining mathematical and formal obligations are resolved. No existing repository file is modified by the commands above.
