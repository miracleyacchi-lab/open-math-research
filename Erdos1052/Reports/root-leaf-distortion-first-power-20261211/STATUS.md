# Verification and synchronization status

- Research read baseline: ab682916c965231b6d725cf7d5a6f150f302f3df (later read succeeded after initial internal connector error).
- Shared ledger at read baseline: e30eeac98b92ea37921ec66565d8e61ed5ac765b.
- Official R2 Contents API returned HTTP429 (haproxy queue timeout). No GitHub requests or writes after this rate limit. Previous exact official definitions retained as provenance, not a new audit.
- Proposed main-only destination: Erdos1052/Reports/root-leaf-distortion-first-power-20261211/.
- Python standard-library exact regressions executed twice, stdout byte-identical (`cmp` PASS). `check.log` records the actual output. Actual E controls all outside the assigned H2 (e<41).
- Section A/B proofs elementary; Section C uses previous weighted sieve lemma, not fully independently rerun. Effective terminating enumerations not numerically executed.
- Lean/Lake absent; no formal declaration, kernel verification, axiom audit, official checker or PR. No new official node solved.
- `manifest.json` records exact local source bytes. Resume by reading fresh main and ledger, checking existing report path, then atomic additive nonforce expected-head publication with equivalent storage guard. If shared ledger exceeds practical API budget use the separate immutable ledger entry. Do not store ZIP, build products or dependency caches in Git.
