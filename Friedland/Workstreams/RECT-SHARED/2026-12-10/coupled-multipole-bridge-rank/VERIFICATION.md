# Verification and provenance
Executed locally on NumPy 2.3.5, Numba 0.65.1, using exact int64 modular elimination and bounded integer products.
  OPENBLAS_NUM_THREADS=1 python -u check.py
  python3 arithmetic.py
  OPENBLAS_NUM_THREADS=1 python -u curve_controls.py
The last command reached a 45-second execution limit; curve.log is its completed prefix, with the last GF1013 case excluded. The first two ran to completion. No rank-based reseeding. Actual modular nullspace bases may vary by prime. Arithmetic scan compares only two sufficient gates, not all historical research. The 10 H2 checks and 9 completed H3 literal checks are supporting finite evidence; the general results have mathematical proofs.
Executed local Git blob hashes:
bounds.py 79dadfb1838f0c5d2f70e0d7373927a2fb85c895
check.py 053d42364e8f7b0a93bf8fc9a38a362f8d70372f
arithmetic.py 9e0279301d1e703fbc902d9e5af312dfb0dc11d4
curve_controls.py 84cfd9071d5d890a58188c1d95bbac2b3b0d5d92
actual.log 0e4e47fdb3be72e44c699ca3b08bb864544f5d69
arithmetic.log 9ae1ecae9f05cdbd882f719742d152a881ef4ed5
curve.log 5be5e719877ac8d0a86ecc9fc30eab46f895a51e
No Lean, official checker, or formal submission. No proof of either full target. No complete archival novelty audit.
