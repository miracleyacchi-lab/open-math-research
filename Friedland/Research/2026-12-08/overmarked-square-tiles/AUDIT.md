# Executed verification and scope

Commands:
- OPENBLAS_NUM_THREADS=1 python -u verify.py
- OPENBLAS_NUM_THREADS=1 python -u independent.py
- python scan.py

NumPy 2.3.5, Numba 0.65.1. Exact integer modular elimination, primes 1009 and 1013. All 41 tile templates per prime, all prefixes, final SUMMARY 82 passed 0 failed attempts unresolved []. Initial version with (4,5) instead of (7,8) produced base rank44 rather than45 in five trials per prime (known defective tile); replaced it, not extrapolated. All seeds for final certificates in verify.py, all trial0. No floating-point rank.

Independent original three-arm rank log:
7 8 9 1009 147 147
7 8 9 1013 147 147
15 20 19 1009 675 675
15 20 19 1013 675 675
16 21 25 1009 768 768
16 21 25 1013 768 768
18 24 28 1009 972 972
18 24 28 1013 972 972

Exact arithmetic scan stdout:
counts total,old,new,new_not_old,floor_k0: [187226, 0, 2694, 2694, 725]
examples: [(9, 10, 34, 8, 11), (9, 12, 42, 10, 14), (9, 14, 51, 12, 17), (9, 16, 60, 14, 20), (9, 19, 73, 16, 24), (9, 20, 77, 17, 26), (9, 21, 81, 18, 27), (9, 22, 86, 19, 29), (9, 23, 90, 20, 30), (9, 24, 95, 21, 32), (9, 25, 99, 22, 33), (9, 27, 108, 24, 36)]
max k: 249

Local manifest (remote proof is condensed):
1bb4465bf15199ebdb4e70732394a401775ed53658830b39040b79180e55ac36  PROOF.md
05757f0412f0e7213b39c9047483b5383c407e9e343b13093064c91a75c1cb8f  verify.py
dd21090a927cbefd67c9b838f67806dac52c8de4c2d2c17d1be51eb5c2564772  verify.log
7865f9ae9c28c82100565798d8902076e50e5c796c515c06a66ff6f90505f87d  first_attempt.log
275c8c20ef67a8ac8e1021619439c8e25e714d3493813f6d2f00bd0049f3d1d1  independent.py
b7209392430baefacc8ca9df7f06100494bd0026e608b6c5e85d0ad95cb21e38  independent.log
da80e31ec6c37dc79e4fc19f0c658857b9ab53a2d6297750f2b6d282d7260a75  scan.py
2e8af1a2b3b9448ee65b102e80554e8b24b45913da50e16af7da49b01759458e  scan.log
c57edf3da41de33200be2e6f2c261c7e05f2f36268a8d1371721973ae13bf3bb  SquareOvermarkTileBudget.lean

Git blobs of three executed scripts and Lean candidate checked against local git hash-object: b048e99bdbb6179d718b5c126367306d13ec9498, 8403c974e8168ed3e18bb55454930c91505c009d, e8e1cc79db409d0d78c939fdc39c5b2b84495a5e, d5b004cbc0788e392e43c0e7bd233398a2b124ca. Local Lean/lake unavailable; geometry unformalized. Prior CI47848288392 job146729878034 completed success including kernel/axiom step, not certification of this new theorem.
