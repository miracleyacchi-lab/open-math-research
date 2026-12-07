# Executed verification record
2026-12-07 JST. Exact integer / finite-field calculations; not Lean acceptance.
Commands: python scan.py; python family.py; OPENBLAS_NUM_THREADS=1 python -u verify.py; after timeout OPENBLAS_NUM_THREADS=1 python -u -c 'from verify import full_test;full_test(11,26,3,1013)'.
Git blob readbacks match executed local source: scan.py 708506973c52dea5e47715c3cfd50de5d88df9e1; family.py cb6c25d3859f3b59de970038c083851b43a014b8; verify.py 0cdeb9b112197267290bee7a5bb2108496ebc7ca; Lean candidate b3651bc2681d46266c19dfac1659b33245326758.
Raw stdout:
```
k>h total 15230 eligible 15230 direct 9362 rounded 67 perfect 4 perfect_closed 1
examples [(9, 27, 7, 8, 21, 2, 0, 2, False), (11, 26, 8, 9, 19, 3, 0, 1, False), (11, 44, 9, 10, 36, 2, 0, 1, False), (12, 54, 10, 11, 45, 2, 0, 1, False), (13, 38, 10, 12, 32, 2, 0, 2, False), (13, 65, 11, 12, 55, 3, 0, 2, False), (14, 46, 11, 13, 38, 2, 0, 1, False), (14, 47, 11, 12, 37, 2, 0, 4, False), (14, 76, 12, 13, 67, 2, 0, 1, False), (15, 54, 12, 14, 46, 2, 0, 2, False), (15, 89, 13, 14, 79, 2, 0, 2, False), (15, 90, 13, 14, 78, 3, 0, 1, False), (120, 371, 91, 108, 333, 2, 168, 636, True)]
fail examples [(7, 14, 5, 6, 10, 20, 1), (8, 20, 6, 7, 15, 16, 1), (9, 26, 7, 8, 22, 44, 1), (10, 20, 7, 8, 15, 56, 2), (10, 34, 8, 9, 29, 30, 1)]
LOCAL_GENERIC_MARKS 576 PASS
ACTUAL_AND_LIMIT 1009 (14, 14, 14) k,h 6 5 bound 44 limit 44 actual 0 strip_retries 0
ACTUAL_AND_LIMIT 1009 (18, 27, 27) k,h 8 7 bound 0 limit 0 actual 0 strip_retries 0
ACTUAL_AND_LIMIT 1009 (22, 26, 26) k,h 9 8 bound 0 limit 0 actual 0 strip_retries 0
ACTUAL_AND_LIMIT 1013 (14, 14, 14) k,h 6 5 bound 44 limit 44 actual 0 strip_retries 0
ACTUAL_AND_LIMIT 1013 (18, 27, 27) k,h 8 7 bound 0 limit 0 actual 0 strip_retries 0
ACTUAL_AND_LIMIT 1013 (22, 26, 26) k,h 9 8 bound 0 limit 0 actual 0 strip_retries 0
FAMILY_PARAMETER_CHECKS 10000 PASS (integer identities; not a proof by extrapolation)
```
Last ACTUAL_AND_LIMIT line from separate replay after initial invocation timeout. No assertion failure or strip retry in completed suite. Independent actual slopes, not evaluation along prescribed one-parameter curve. SHA256 of local files:
```
fd1bf397def76b5bcd195be21440d56e72afc8c79cb47ca6a052f5944dda3081  scan.py
f73b7a9d88fa1bb765470666679097d670cd29777f28bbf6e92fc120e3ef9670  verify.py
4648b4fa9ea51a0babc3d848645260249162442789cc19bce9448d664081f87b  family.py
a97462f7316d55e286c9fe8e1da52413aa850c35b937eb75755e1220faaa95af  GenericCoreQuotaArithmetic.lean
9f275fcf3b033272dd31766c51d2f07b9d057d6e25a617408d3e975612f7170a  scan.log
ba4bf09b9823e01b28f54becd1a2952fe8c03f5c56c9f5aa37934af1da99ac23  verify.log
34ee81f7c7d521b96ca7bed87125562702ca2c39f1d8a2b6b02c8c50a02e549f  replay_last.log
58f343a3d0f2b760c212a6bba20cff79e7e3b4c8417807ee099a2a5f374e7026  family.log
```
No local Lean/lake; no formal geometric transfer, no official checker/submission. Arithmetic counts are applications of proved sufficient condition, not new historical resolutions.
