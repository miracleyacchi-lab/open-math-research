# Actual execution and verification scope

Prior TensorGraphDual root commit 0242d3e45c5c32d90cb46ac1936a6400eb3d7c52, push run 47312744386, job 144971965479 completed/success; pinned versions/coverage, build/kernel/audit, verified commit report successful. Only prior arithmetic helpers.

Actual raw log (verify.py, Python NumPy/Numba exact modular elimination; SciPy integer cost matching):
```
PACK {'plain': 1999, 'plain_capacity_one': 1755, 'plain_deleted_two': 1185, 'bounded': 300, 'bounded_capacity_one': 290, 'bounded_deleted_two': 284, 'anchor': 300, 'anchor_capacity_one': 264, 'anchor_deleted_two': 238}
MIXED {'literal': 80, 'full': 78, 'assigned_full': 74, 'coupled_stronger': 6}
FAMILY 10000 arithmetic instances
```
Actual plan.py log:
```
PLAN 206 30 78 1545 {'rows': 206, 'mixed_3_rows': 103, 'hole_prime_rank': 270}
```
Both executions succeeded. One sampled capacity vector exceeded necessary unit count, excluded before packing. 80 small literal J and selected limit rank tests GF1009/1013, all actual>=coupled>=assigned. All 206 row combinatorial certificates in d7 plan; selected six rows' hole rank/transpose GF10007/10009 only, not dense full J. Full scripts/logs in conversation ZIP SHA256 a9723f3132a0198202ace2009d1179293a806ca75b552c4f4717b84147294a40, CRC/8 manifest hashes checked. Repo proof is concise version, not byte-identical. Reproduce python -u verify.py; python -u plan.py (ZIP); arithmetic_replay.py (repo).
Local lean/lake absent. New helper only 5 arithmetic statements, unverified until matching commit CI success. Pinned Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. lake exe cache get; lake build --wfail; lake env leanchecker ResearchVerification; namespace audit only allowed propext, Classical.choice, Quot.sound. Geometric proof not formalized, original conjecture remains open. No old-repo operation or formal submission. Prior proof dependencies and limits in PROOF.md.
