# Exact checks and limitations

Local execution on 2026-12-06. GF10007 and GF10009, seed 2026120611 (Grassmann 2026120612), exact NumPy/Numba modular elimination. Final output:
```
SUMMARY 10007 cases 35 improved_common_limit 15 full_cluster 28 retries 0
SUMMARY 10009 cases 35 improved_common_limit 15 full_cluster 28 retries 1
SUMMARY 10007 cases 25 exact derivative blocks 1597 full 23 literal 5 retries 0
SUMMARY 10009 cases 25 exact derivative blocks 1597 full 23 literal 5 retries 0
q=2..60 parameterized critical t=1,d=1: 18448 improved same-axis gain 18437 sum added gain 813270 new zero after prior gcd rounding 6 brute optimization checks 521 max gain 106 example (60, 167, 406, 559, 33541, 121, 227)
independent box exact set agreement 484
symbolic family arithmetic corroboration q=4..10000 PASS (not a finite proof of the family)
```
First two lines: common two-form pencil construction, exact probe spans and coefficient projective differential rank (all 70), independent graph-projection derivative agreement and finite-eps/L internal regularized rank lower bound (all 70). Four literal original Jacobian checks met lower bound, not full. Initial matrix-shape error and complement-size mistakes corrected before final run; one retry in final random samples. Last two modular lines: independent pivot chart/annihilator derivative agreement, 3194 actual row/mark blocks; 46/50 full, four excluded controls corank one; 10 literal original Jacobians attain bound, six full. Arithmetic comparisons selected previous common-K same-axis bound, not strongest all-method or literature novelty. No negative modular defect inference; no new unconditional all-format theorem.

Local SHA256:
PROOF.md 3e30c6c80907fe7f292a2f34319038fbb4ecc88a894ce6a08b0c7fb337d81630 (full local version; repository concise version)
verify.py ffd3925bac34a56a546b2852f24c350b8b614bdf2acabf1e39938cd15888404d
verify.log 15b2062f36cb65675c3691b5c1d24942f8ec5270b965aaed6d3a9b7df710f66f
modular.py bf686a9546e355a05cdbdc761fb000a46f2e05bb0968c22f5fe5469efb95c560
grassmann.py 4196601db198cace3ffe9eca67a7922133bacb195fd4db2db947f8f462ecf27f
grassmann.log e5ad05179aea11522c758b1c5bc650552b3a8c0418f053f1604b5e425eb84842
bounds.py 33fece6f3cc749c3eb5b528ec53029fabc680413501d08db6493a7b88e51e4da
bounds.log dd82328d0dde1687fd02a2fc95226b42c1db4e83da61fff6e66ce1687eafd960
FullMarkPencilArithmetic.lean cd55fe17aefa5626a7e83905986698c8129b6ba01826ea50bf11349064b13fe3
initial_failure.log eb6f78f2ccdfa2c1b0b6fedf1ab976e8344f9c1c42a62121ec2ba4aa010d3bfa

Replay OPENBLAS_NUM_THREADS=1 python -u verify.py; OPENBLAS_NUM_THREADS=1 python -u grassmann.py; python bounds.py. Full raw logs in local archive. Local Lean/lake absent; arithmetic-only candidate, fixed Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, FC 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Use lake build --wfail, explicit lake env leanchecker ResearchVerification, namespace axiom audit allowlist. Prior common-cluster run47600874303 failed two unnecessarySeqFocus warnings under wfail; corrected explicit equality and rw at 4471ad6aed77920ee00d97aa34defc06e790497f, push run47605177819 success (exact logs check separately). No official checker or old repo writes.
