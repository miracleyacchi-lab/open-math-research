# RECT-H3 Lean foundations (partial, 2026-12-16 JST)

Target: [official RECT-H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3), upstream definition blob [e14cfa345c4ce68b585750a8d302e50e45d18b4e](https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/e14cfa345c4ce68b585750a8d302e50e45d18b4e). The blob was directly read. Strict upper inequality, original ceiling, grid D=2abc+1, and the common-factor quantifier order are preserved. The inclusive boundary is a separate conditional extension.

This is a **partial Lean candidate**, not an asserted proof of any additional H3 parameter region. No numerical cutoff, ratio bands, or new finite-case assertions are imported. No existing H2 sources or root aggregator are modified.

## Dependency DAG and scope
- `RectH3.ExactTarget` ← `RectH2.ExactTarget` (actual span reused) ← `BoundedGrid` (arbitrary three-axis grid lifting, upstream R1).
- `RectH3.TangentBridge` ← ExactTarget + `GroupedCollisionGlue` (literal tangent action and genuine conormal bridge).
- `RectH3.CertificateBridge` ← TangentBridge + `TensorBorderGlue` (column-extension identity). Integer actual factors, actual minor selection, row enumeration equivalence; the complex witness follows even without bounded input coordinates.
- `RectH3.PrimeTrace` ← CertificateBridge; adapted from the existing fixed-101 `CompactModularElimination` checker, with prime as explicit parameter. The trace checker establishes invertibility, not just a numerical rank count. It checks the supplied literal minor, not arbitrary entries.
- `RectH3.Smoke` ← PrimeTrace; tiny positive and negative tests at modulus 1009. These are checker regressions only, not H3 formats.

Pinned existing source blobs at inspection:
- `RectH2/ExactTarget.lean` 0cef874056c1467771328adf1ed06987d729ff6d
- `BoundedGrid.lean` 2ba498e5452869b49faafb7218f1e5af5caef0f6
- `GroupedCollisionGlue.lean` 05aa96e420533995e2ea18bea171928cb754d491
- `TensorBorderGlue.lean`  f4617a3edf1bcb15be70cf91fd749b8f4b0c90c7
- `CompactModularElimination.lean` e56819b3e36d73b15c61ff2226b1144307418e60

## Status
- Candidate source: built as a standalone, additive workstream.
- Local Python verifier syntax: checked.
- Lean/kernel/axioms: **pending**, until actual scoped verification evidence exists.
- Official H3: **open**; all analytic and combinatorial rank proofs still need to be connected to the explicit premises.
- Official acceptance: not attempted.

## Replay
```bash
python3 scripts/verify_rect_h3_foundations.py --output /tmp/rect-h3-evidence
```
Pinned repository toolchain is leanprover/lean4:v4.33.1. The script builds the five named modules only, runs leanchecker, and audits their printed theorem axioms against propext, Classical.choice, Quot.sound.

Next priorities after a verified baseline: prove the rank/cardinality bridge for actual critical matrices; import stable short-third/upper-boundary geometry after an independent audit; generate a resource-bounded certificate replay only where it remains mathematically necessary.
