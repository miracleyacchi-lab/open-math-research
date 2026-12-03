# UCRT64 offline verification — auxiliary results only

Use a fresh directory; do not overwrite the existing repository or research files. The ZIP contains a top-level directory `e1052_gap_growth_20261203`. Example (adjust the actual extraction directory):

```bash
cd /c/m/e1052_gap_growth_20261203
sha256sum -c SHA256SUMS
PYTHON=python bash RUN.sh
```

The script reproduces both Python regression outputs in temporary files and compares them with the saved JSON. It performs no network or Git operations. A successful Python run verifies the finite regression evidence, not the original H2 and not Lean compilation.

If the previously prepared pinned FormalConjectures workspace and all dependencies are already cached, run from that workspace, with the extracted bundle path adjusted:

```bash
P=/c/m/e1052_gap_growth_20261203
cat lean-toolchain
elan toolchain list
# Proceed only if the required toolchain and mathlib are already installed.
# Do not run dependency update or install commands for this offline check.
lake env lean --version
lake env lean "$P/GapGrowthArithmetic.lean" > "$P/lean-local.log" 2>&1
rc=$?
printf 'LEAN_EXIT_CODE=%s\n' "$rc"
cat "$P/lean-local.log"
```

The reported historical mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474` (v4.33.1 in the inherited report). Compare your local actual `lean-toolchain` and `lake-manifest.json` with the pinned official setup; do not upgrade them for this candidate. If the workspace/toolchain/dependencies are not cached, stop instead of starting network downloads. The exact local Lean version and checker revision are unverified in the present runtime. Inspect all seven `#print axioms` reports and require a zero exit code and only allowed standard axioms (`propext`, `Classical.choice`, `Quot.sound` as applicable). Any error, missing report, or forbidden axiom must be retained and corrected before counting a new accepted declaration. In particular the uncompiled candidate uses `omega`, `exact_mod_cast`, `field_simp`, `gcongr`, and `ring`; tactic compatibility has not been tested. Do not weaken the statements to get a successful log.

The forest-tail estimates, spacing inheritance, limit arguments and connection to original H2 are not all formalized here. The official checker is absent in this environment, and no original proof is supplied. Do **not** put this file into the official `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.lean` path or submit it as DONE. `target_from_log.txt` is a manually recovered display of the type, not the authentic parent file. The exact original type and one-file checker must be checked locally once a complete mathematical proof exists. No repository state is changed by the proposed auxiliary check.
