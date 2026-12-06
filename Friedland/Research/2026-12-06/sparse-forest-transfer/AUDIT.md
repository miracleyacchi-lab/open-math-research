# Verification summary, 2026-12-06
Exact finite field integer arithmetic (NumPy/Numba); no local Lean or Lake. Commands in this directory: OPENBLAS_NUM_THREADS=1 python -u path_verify.py; python -u repair.py; python -u tree_literal.py. Full 1185-format path attempt timed out, then deterministic 59-format subset completed. No incomplete run counted.

path_verify: GF1009/1013 each59; prefix vs direct residual rank all118/118; path full51/52, dense full56/56, private bad5/4, boundary bad3/3, alternative cuts recover0/0, maxd18. Three excluded odd 3-square controls remained corank1. repair: shared-only path recover2/1; greedy full56/56, 11/10 added genuine coefficients total, max3. Dense used as comparator/stopping target, not as an assumed proof. tree_literal: 100 abstract tree/multiplicity checks per prime, all match; actual original independent full Jacobians (6,7,11),r21 rank462, path delta2 repaired0 with2 added coefficients, and (6,9,15),r29 rank810, path delta3 repaired0 with3 additions, in both primes. Third attempted literal tuple skipped by parameter guard, not counted. Raw log summaries:
cases 59 from 1185
prime 1009 comparisons 59 pathfull 51 densefull 56 privatebad 5 boundarybad 3 alternative_cuts_recover 0 maxd 18
prime 1013 comparisons 59 pathfull 52 densefull 56 privatebad 4 boundarybad 3 alternative_cuts_recover 0 maxd 18
prime 1009 initial 51 shared_path_recover 2 greedy_full 56 added_coefficients 11 max_added 3
prime 1013 initial 52 shared_path_recover 1 greedy_full 56 added_coefficients 10 max_added 3
abstract forest recursion 1009 100 PASS
literal 1009 (6, 7, 11) r 21 path_delta 2 repair_delta 0 add 2 original rank 462 of 462
literal 1009 (6, 9, 15) r 29 path_delta 3 repair_delta 0 add 3 original rank 810 of 810
abstract forest recursion 1013 100 PASS
literal 1013 (6, 7, 11) r 21 path_delta 2 repair_delta 0 add 2 original rank 462 of 462
literal 1013 (6, 9, 15) r 29 path_delta 3 repair_delta 0 add 3 original rank 810 of 810

Local SHA256 (full raw files in conversation bundle; exact remote code blobs verified):
path_verify.py 31a86d9405cebf6ef5fc2961049df34c1e183a8957e12c6ebef67a069bc473c3
repair.py aa93bde9f9de3e32142da47dabea5d9635b9ce88cf7d670dca8588ef99888316
tree_literal.py f21c5b7de9f81c759fa901383f79228dba336be92ae7a8767a47f4a96c626808
path_verify.log 0c9c976435a0d1b9af30527fc56af3da96ba9f142de19ec0b7b98cde316afd39
repair.log a2ae22db08af8056520d85aeb6ead06b41e22edf5b6683d205b0f136ec87a4c1
tree_literal.log 6e53d0a0ca71f72899530fc09f37e3d9b0f10189db1a26a96aed6a8f8f6f351b
SparseForestArithmetic.lean 58d3a6f096f05215a2725efd469c74f2dadb84a6467f2acd401eb128583ccec8
Full local proof a80991c035e9c902c7a9a0bd35837dcd82d1ee9f7fffe32170ae428e34fc0e45 (remote concise proof differs in bytes). Arithmetic candidate only, no geometric formal verification or official checker. Nonzero literal minors lift to C; finite tests do not prove generic full rank universally.
