# Degree-distance execution record
Endpoint scan: {'formats': 1894, 'improved': 1318, 'new_zero': 14, 'coprime_improved': 495, 'coprime_zero': 0, 'conditional_improved': 234, 'conditional_zero': 24, 'conditional_coprime_zero': 2}
All directions scan: {'formats': 1894, 'additional_improved': 642, 'additional_zero': 2, 'coprime_improved': 258, 'conditional_improved': 311, 'conditional_zero': 11}
New endpoint-zero shapes: (3,5,6), (3,7,10), (3,8,8), (4,6,8), (4,8,15), (4,10,12), (4,14,16), (5,6,9), (5,8,15), (5,10,18), (5,10,28), (5,13,17), (5,16,21), (6,7,20).
Additional all-directions zero shapes: (4,9,20),(5,7,8).
Comparisons to one-step degree baseline only; not newly solved conjectures.

Independent replay:
REPLAY prior_1009_3_11_17 551 corank 10
REPLAY prior_1009_4_10_23 910 corank 10
REPLAY prior_1013_3_11_17 551 corank 10
REPLAY prior_1013_4_10_23 910 corank 10
REPLAY shared_1009_10_4_23 920 corank 0
REPLAY shared_1009_11_3_17 561 corank 0
REPLAY shared_1009_4_10_12 480 corank 0
REPLAY shared_1009_4_6_8 192 corank 0
REPLAY shared_1009_5_3_6 90 corank 0
REPLAY shared_1013_10_4_23 920 corank 0
REPLAY shared_1013_11_3_17 561 corank 0
REPLAY shared_1013_4_10_12 480 corank 0
REPLAY shared_1013_4_6_8 192 corank 0
REPLAY shared_1013_5_3_6 90 corank 0
REPLAY_ACCEPTED 14

SHARED ZERO SPLITS (4, 6, 8, 12) [(5, 0, 0)]
SHARED ZERO SPLITS (11, 3, 17, 20) [(2, 0, 0)]
SHARED ZERO SPLITS (10, 4, 23, 27) [(4, 0, 0)]
CANDIDATES (3, 11, 17) [(2, 2, 1, 5), (2, 5, 1, 5)] AFTER []
CANDIDATES (4, 10, 23) [(3, 3, 1, 5)] AFTER []
LAKE_UNAVAILABLE
EXIT_CODE=127

Original archive and source SHA256:
FRIEDLAND_DEGREE_DISTANCE_20261203.zip 79a1b1ee55427a65043f62532b04466d1a1aa7fc2b5d900fd1448b9cb3c20af6
THEOREM.md 32a8116b1786cbca7a96699b8dfa3ecc021efd1fe9d0bc9887870063ce5e8af2
DegreeDistanceArithmetic.lean 50a7949d8c423ec9b965c63ca39c955a4cee6b02f36b322004b7eb4d257cfea3
scan.py da648acfd67f03535533e352e1a95dd462e3e9ce928fa8769cdfe780daaf278d
all_t_scan.py 774e3b6ab918f6326077add0b65edd68952fec73c1916e8fb44e2bd83c8d9f82
verify.py 5ad78c61dd32b069fa4f90352c5ff8317bba09ae43056f9f7b542cc84efe551a
replay.py 2bb1d57dc659ded962ecc89d6dd0ea2699dae9da2a70bcb33e14954e9f508064
witnesses.npz c46919168243242203af9db5039c3be35b5853945ed123aa41df3f7468292ae3
ZIP CRC and manifest verified. Full original code, arrays and logs in conversation ZIP. Repository scan adaptation reuses earlier partial-arm-degree/scan.py and is not separately executed in this commit. No new Lean acceptance.
