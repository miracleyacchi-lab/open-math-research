# Non-destructive offline verification (auxiliary only)

The official target is in target_from_log.txt, a restored display, not an authenticated parent source. This bundle is not a submission-ready solution and must not be posted as one. Historical parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8, mathlib manifest rev 0df444a360eaa60ab8c11dca51a86af692955474 (reported v4.33.1). The exact installed Lean and official checker versions must be determined from the existing pinned workspace; do not change versions or fetch dependencies for this offline check.

Extract the ZIP to a fresh short path, e.g. `/c/m/e1052core` (the archive contains a top-level folder; use the actual extracted folder containing RUN.sh). In MSYS2 UCRT64:

```bash
cd /c/m/e1052core
sha256sum -c SHA256SUMS
PYTHON=python bash RUN.sh
```

The Python check regenerates verification.json and independent.json and compares them. From an already configured FormalConjectures root (containing lean-toolchain, lakefile, lake-manifest.json and cached dependencies), with the pinned toolchain already installed:

```bash
cat lean-toolchain
lake env lean --version
P=/c/m/e1052core
lake env lean "$P/PersistentCoreArithmetic.lean" > "$P/lean-local.log" 2>&1
rc=$?
printf 'LEAN_EXIT_CODE=%s\n' "$rc"
cat "$P/lean-local.log"
```

Only count acceptance of the auxiliary declarations if the actual exit code is zero and all four `#print axioms` outputs appear and contain no unexpected axioms beyond standard allowed `propext`, `Classical.choice`, `Quot.sound`. If the pinned toolchain is absent, do not initiate an installation; record the absence. On errors, retain the entire log and fix the proof terms without strengthening hypotheses. In particular the generic charged-descent bridge uses `omega` on remaining natural budget and mass; the paper proof establishing its step hypothesis from complete packet disjointness must still be formalized. The monotone stabilization lemma is a local arithmetic candidate, not a Lean formalization of countable diagonal extraction. The count inequality avoids reliance on division lemma names. No checker invocation is invented: its exact current command is unavailable; before any eventual official submission, compare the actual parent definition and use the already installed official checker per its one-file rules. No network or Git commands are necessary for these checks.
