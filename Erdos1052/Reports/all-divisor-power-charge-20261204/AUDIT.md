# Audit scope and prior research reconciliation

Frozen source: 22f308587c6b1fb33fbe1732eddec8a20380c678, tree e4e7ec9b5101a5aaeed94764f92709999dd46ada (recursive tree complete, not truncated).
Tracked blobs: 3378 total; 1766 under Erdos1052/ or ResearchVerification/Erdos1052/, 62813953 bytes, 217 Lean, 488 Markdown.
This is a complete inventory of paths at that revision, not a line-by-line proof audit of every file. Some old archive members were not recovered during migration (see RECOVERY_INVENTORY.md). Prior conversation summaries and archived logs do not constitute fresh Lean certification. Direct git access in the current container failed due to DNS; source retrieval used the GitHub connector. Lean and Lake unavailable.

Directly retrieved original or audit files in addition to the ledger:

- Erdos1052/DEDUP_RESEARCH_INDEX_20261203.md
- Erdos1052/Research/2026-12-03/RECOVERY_INVENTORY.md
- MIGRATION_20261203_LEAN_SOURCES.md, VERIFICATION.md, LEDGER_SOURCE.txt
- Erdos1052/Research/legacy/phase9/target_H2.txt (blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623)
- Erdos1052/Research/legacy/phase9/BOTH_FORESTS_COMPACTNESS_AUDIT.md, BOUNDED_EXCEPTION_AUDIT.md, PRIOR_PHASE4_README.md, FINITE_BOUND_SEMANTIC_AUDIT.md, INTERCEPT_INDEPENDENT_AUDIT.md
- Erdos1052/Lean/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean
- Erdos1052/Research/2026-11-30/multiplier-variation/README.md
- Erdos1052/Research/2026-12-01/packet-budget-global/README.md, one-budget-packets/README.md, paired-packet-growth/README.md, packet-leaf/README.md
- Erdos1052/Research/2026-12-02/local-packet-charge-cap/README.md, divisor-chain-cap/README.md, paired-packet-cap/README.md, unconditional-audit/README.md
- Erdos1052/Research/2026-12-03/Recovered/cyclotomic_charge/README.md, source-curve/README.md
- Erdos1052/Reports/primitive-radical-gap-20261204/PROOF.md
- Erdos1052/Reports/global-budget-20261204/AUDIT.md, PSEUDOFOREST_BALANCE.md
- Erdos1052/Reports/supply-and-anchors-20261204/EVEN_SUPPLY.md
- Erdos1052/Reports/packet-charge-distribution-20261204/PROOF.md, audit.py, verification.json

Review depth varied: selected relevant proof sections, exact hypotheses, full core pairing/charge reports and previous all-divisor proof, and recorded verification evidence; not every cited dependency reconstructed. In particular the R2 explicit max(a,e)<=A(L,K) remains conditional on structural bounds, neither of which is established. Prior S-unit/fixed-exception results do not imply unrestricted finiteness. Earlier squarefree-pair results must not be relabelled as new. Current result extends the all-divisor growth rate, not absolute finiteness. Literature-wide priority not established.

Prior exact regression replay: prior audit blob 539bfe7e7f8afbbef3b9c545242ca9440051abec, SHA256 032a410170fb86884657f7682efa1511af30fe71eb04cd81e4a42ca69db2cd6c. Output matched the archived verification exactly:
{"caps":100,"core_gap":4536,"groups":625,"packet":252,"separation":600,"tail":325}
(total 6438). These tests are not counted as new.

External primary sources checked in this session: Subbarao and Warren, Unitary perfect numbers (1966); Wall, The fifth unitary perfect number (1988); Graham, On a conjecture of Erdős (1989); the 2026 Maciejewski preprint; Luchin, Salikhov, Zolotukhina (2019), https://www.mathnet.ru/eng/cheb846, Theorem 1; Matveev (2000), DOI 10.1070/IM2000v064n06ABEH000314, explicit positive-real version in Bravo and Herrera (2020), Theorem 3. No stronger unverified recent linear-form claims used.

No fresh Lean build, official submission, or change of target. Re-read this report before extending the research and retain the stated limitations.
