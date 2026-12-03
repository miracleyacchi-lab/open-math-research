# Primitive radical gap — 2026-12-04

Original target H2 is open. Research synchronization only, not an official submission. The current user explicitly resumed GitHub synchronization using this new repository only. The original offline manuscript and logs are preserved byte-for-byte; their historical references to suspended GitHub communication describe the original research session, not the current upload.

- [Mathematical manuscript](PROOF.md), [original pending ledger entry](LEDGER_PENDING.md)
- [Exact arithmetic tests](verify.py), [independent audit](audit.py), [results](verification.json), [independent results](independent.json), [original execution log](run.log), [environment failure](environment.log)
- [Active Lean candidate](../../../ResearchVerification/Erdos1052/PrimitiveRadicalGapArithmetic.lean), imported by ResearchVerification.lean at commit 25b76f347c6845ccfefd0151f30c64dde892b45a.

Original local ZIP SHA256 d330c2f6c9829a5439eb2b35c3e7668889d18de76666a68d76de6f78665ca60e. ZIP integrity checked during upload; ZIP itself not uploaded. Ten exact source/log files are synchronized. SHA256SUMS is adapted to the new directory layout. Old standalone UCRT64.md and import-pending file are superseded here; the originals remain in the local ZIP. This round verifies transfer integrity, not a new mathematical proof or rerun of the prior calculations.

## Reproduction (in existing pinned checkout, UCRT64)

From repository root:
```bash
(
  set -e
  cd Erdos1052/Reports/primitive-radical-gap-20261204
  sha256sum -c SHA256SUMS
  t=$(mktemp -d)
  python3 verify.py > "$t/verify.json"
  cmp verification.json "$t/verify.json"
  python3 audit.py > "$t/audit.json"
  cmp independent.json "$t/audit.json"
)
```

Python 3 and SymPy required. With the already-installed pinned Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 / Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53:
```bash
lake build --wfail
lake env leanchecker ResearchVerification
lake env lean ResearchVerification/Erdos1052/PrimitiveRadicalGapArithmetic.lean
```

The four arithmetic declarations require actual kernel build, explicit-root replay and axiom audit (allowlist: propext, Classical.choice, Quot.sound). This does not formalize the forest result or original H2. Consult VERIFICATION.md and RESEARCH_WORKFLOW.md. No official checker or submission performed. Prior offline environment lacked Lean/Lake; see environment.log. Do not treat source presence as verification.
