# Offline verification only (no GitHub or official submission)

Unzip to a fresh short path, e.g. `/c/m/e1052packet`. The ZIP contains a top-level directory; use the actual directory containing `RUN.sh`. Do not overwrite existing work. From MSYS2 UCRT64:

```bash
cd /c/m/e1052packet
sha256sum -c SHA256SUMS
PYTHON=python bash RUN.sh
```

The last command checks both standard-library Python programs and compares the regenerated JSON. It does not prove H2. If an existing pinned FormalConjectures workspace is already prepared with dependencies and toolchain cached, run from that workspace:

```bash
cat lean-toolchain
lake env lean --version
P=/c/m/e1052packet
lake env lean "$P/CyclotomicChargeArithmetic.lean" > "$P/lean-local.log" 2>&1
rc=$?
printf 'LEAN_EXIT_CODE=%s\n' "$rc"
cat "$P/lean-local.log"
```

Do not initiate dependency or toolchain installation if absent. Check the actual pinned Lean and mathlib manifest against historical recorded rev `0df444a360eaa60ab8c11dca51a86af692955474`; the exact installed version is unconfirmed here. Inspect all six axiom reports for only the standard allowed axioms (`propext`, `Classical.choice`, `Quot.sound`) and exit code zero before accepting even auxiliary results. A zero exit code does not establish the original goal. If any tactic or lemma name is incompatible, retain the error log and repair the script without changing the theorem's assumptions. In particular `bernoulli_nat` uses `push_cast` and `nlinarith`; the whole mathematical packet grouping and the graph normalization are not yet formalized. The parent/source exact type and checker are missing here. Before official submission, compare the actual parent and follow the installed official checker rules. Do not copy this auxiliary file into the official proof path; there is no complete H2 proof to submit. No remote operations are required or authorized by these instructions.
