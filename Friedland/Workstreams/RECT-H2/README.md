# RECT-H2

[Workstream index](../README.md) · [Exact IDs](../targets.json)

Target: `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H2`
with 5≤b<c<2(b-1), a=3. The official definition at blob e14cfa345c4ce68b585750a8d302e50e45d18b4e was reread on 2026-12-12.

**Status:** canonical paper proof assembled relative to pinned prior proofs; faithful Lean source batches underway, exact unconditional endpoint not implemented, no official checker or submission. RECT-H3 and SQUARE-H2 are separate.

- [Canonical paper](../RECT-SHARED/2026-12-12/unbalanced-chain-complete-h2-paper/PROOF.md)
- [Formalization policy](FORMALIZATION_POLICY.md)
- [Stage 1 arithmetic and exact target map](2026-12-12/faithful-lean-stage1/SOURCE_MAP.json)
- [Stage 2 actual partial tangent and common factors map](2026-12-12/faithful-lean-stage2/SOURCE_MAP.json)
- [Stage 3 canonical pair map](2026-12-12/faithful-lean-stage3/SOURCE_MAP.json)

Active Lean files: `ResearchVerification/Friedland/RectH2/`. The most advanced current *source candidate* endpoint is `DenseSupportWitness.exact_of_remaining_gates`: the original adjacent-width theorem is called directly by `PaperAssembly.complex_of_paper_gates`, and `dense_gate`, `unequal_gate`, and the newly assembled `aligned_gate` supply three local branches. Two explicit geometric obligations remain in this candidate: the nonadjacent formats outside the narrow strip not covered by `DirectSimpleCase`, and unbalanced. `DirectSimpleCase` incorporates the already implemented ordered/zero-remainder floor cases and the direct floor-zero aligned case of f1228468 §5. The aligned assembly has not yet passed strict Lean verification; its source-level discharge is not a verified theorem. These are source-level statements only until strict build/kernel/axiom checks of the exact revision succeed. The endpoint is NOT the unconditional theorem.

Strict verification command from a clean separate research checkout:

```bash
lake exe cache get
python3 scripts/verify_rect_h2.py
```

Do not use the square desktop runner to classify this independent route. All strict checks remain required before official submission. 
