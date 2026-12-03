# Normal-line boundary verification
2026-12-03; exact integer modular elimination GF1009 and GF1013, NumPy 2.3.5, Numba 0.65.1. Proof is a mathematical result with finite seed certificates; not full conjecture or Lean acceptance.
- Per prime: 31 pole/grid evaluation certificates, 52 mixed dummy constructions, 330 reduced prefix checks, 155 original derivative matrices, 2 full global matrices ((3,9,8), r=12; (3,13,12), r=18), all passed.
- Per prime: 31 normal-span constructions including square perturbation; 131 actual projected derivatives, including corrected t=2,b<p formula; all passed.
- Literal seed ranks, independently checked on original and transpose, identical at both primes:
  u=0: [32,34,36]
  u=1: [36,39,42,44,45]
  u=2: [40,43,46,49,52,54]
  u=3: [44,47,50,53,56,59,62,63]
  u=4: [48,51,54,57,60,63,66,69,72]
  4x4 normal span: 7.
  62 exceptional prefix checks and 2 square-span checks. Standalone replay independently executed: ALL_LITERAL_SEEDS_PASSED.
- Initial unoptimized verification stopped at a larger global matrix; the optimized declared suite omitted that case and completed. Initial projection script covered only a=3 for t=2; final script uses d'=2 for all t=2 and tests a=3..8. Do not use the incorrect uniform expected formula when t=2,b<p.
- Local full verification bundle FRIEDLAND_NORMAL_LINE_BOUNDARY_20261203.zip SHA256 2b36e98e16b5df3181234f611c4f36a84cb9e130fe59ec46d7bd1e6ac0c67052 (16 entries, CRC checked). Contains executable scripts, literal seed data, successful and initial logs, SHA256SUMS, proof URL. Repository SEEDS.json expected git blob 0b836dab01e9c8dd7a32ebe945d33a43966e9e1b; replay.py expected blob 597bc79372c3cb405e1c0d19696924b6e8d284d9.
- No Lean/lake in local environment, no new kernel validation or official submission. The geometric proof remains to be formalized.
