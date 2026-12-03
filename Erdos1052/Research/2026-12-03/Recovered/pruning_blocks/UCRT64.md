# Offline verification in existing pinned UCRT64 workspace

Extract to a new directory (e.g. /c/m/e1052_pruning_blocks_20261203), not over the repository. In MSYS2 UCRT64:

```bash
P=/c/m/e1052_pruning_blocks_20261203
cd "$P"
sha256sum -c SHA256SUMS
bash RUN.sh
```

Python 3.10+ standard library. These exact arithmetic results do not establish Lean acceptance.

For the auxiliary Lean candidate, use an already installed toolchain and already cached dependencies in the previously pinned FormalConjectures workspace. From that workspace:

```bash
P=/c/m/e1052_pruning_blocks_20261203
cat lean-toolchain
elan toolchain list
# Continue only if the matching toolchain and dependencies are already installed.
lake env lean --version
lake env lean "$P/PruningBlockArithmetic.lean" > "$P/lean-local.log" 2>&1
rc=$?
printf 'LEAN_EXIT_CODE=%s\n' "$rc"
cat "$P/lean-local.log"
```

Historical manifest mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` (reported v4.33.1); parent blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`. Do not run lake update, toolchain installation or remote git commands in this check. Verify actual local toolchain/manifest. Require exit code zero and all five reports with only permitted standard axioms as applicable (propext, Classical.choice, Quot.sound). The finite-sum and nonlinear tactic scripts are untested on the pinned environment; retain any errors and repair without changing propositions. The cited S-unit theorem is a paper input; no proof or formal bridge to it is provided here.

The historical official proof path is `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.lean`. The restored display is in target_from_log.txt. No authentic parent source or official checker revision is mounted. Do NOT submit this auxiliary file as H2 or overwrite any official file with it. A full one-file submission requires the unresolved uniformity and complete formalization, including ESS or a substitute. No GitHub or official submission operation is part of these steps.
