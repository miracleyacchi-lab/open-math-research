# Offline reproduction in MSYS2 UCRT64

Extract the ZIP into a new directory (example `/c/m/e1052_anchor13_20261203`). Do not overwrite the existing repo. From that directory:

```bash
cd /c/m/e1052_anchor13_20261203
sha256sum -c SHA256SUMS
bash RUN.sh
```

This checks the exact rational certificate with two standard-library Python implementations. It does not prove the Lean theorem. For the auxiliary Lean file, use the already pinned and cached FormalConjectures local workspace. Check `lean-toolchain`, `lake-manifest.json`, and `elan toolchain list` first. Only proceed if installed locally; no fetch/update/install is required or requested here. From the pinned workspace:

```bash
P=/c/m/e1052_anchor13_20261203
lake env lean --version
lake env lean "$P/Anchor13Arithmetic.lean" > "$P/lean-local.log" 2>&1
rc=$?
printf 'LEAN_EXIT_CODE=%s\n' "$rc"
cat "$P/lean-local.log"
```

Require exit zero and six axiom reports without unexpected axioms. No compiler or checker was available in this run; tactic scripts are untested. Fix any errors without changing statements. Historical mathlib pin 0df444a360eaa60ab8c11dca51a86af692955474 (reported v4.33.1), historical parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. Actual source and exact checker version not mounted. Official proof path is `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.lean`, parent `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean`. Do not submit Anchor13Arithmetic.lean as that proof. It is missing the formal forest normalization, path proof, finite certificate and original global upper bound. No network operations, Git changes or submission commands in this package.
