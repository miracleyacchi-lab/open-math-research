# Verification and provenance
2026-12-11 JST. Archive friedland_mixed_stride_proof_20261211.zip, 22823 bytes, 29 files, CRC test passed. SHA256 d661592c1252c5f1f355a9be6873bc27500c8c642d0241980479c6278fe808db.
New current-turn local executions:
- check_derivative.py: d=1..25, GF1009,1013. All 50 base ranks d+1 and enlarged ranks d+2, exact nonzero quadratic coefficient.
- check_actual_coefficients.py: actual E_R construction with individual low-node weights, d1..7 both primes, exact Rhat4/Rhat5 coefficient formulas, 2828 scalar identities, 14/14 ranks d+2.
- jet_replay.log, same deterministic factors, both primes:
  (b,c,r)=(11,15,19) full joint33/33, projected2/2
  (33,43,56) full joint300/300, projected3/3
  (45,58,76) full joint560/560, projected4/4
  (247,341,429) projected repair429/429, projected joint858/858; full conic or original huge matrix not assembled.
- triple_new.log, original actual full tangent rank at both primes:
  (5,9,15;r25):675/675
  (5,15,27;r45):2025/2025
  (5,21,39;r65):4095/4095.
- strict_scan.log: b<=300 total44252 old34515 new_strict4084 union34647 added132. b<=600 total178502 old133408 new_strict17638 union134591 added1183.
Recovered earlier unregistered local work: full logs and original code in archive; 12 full conic-jet rank checks, 20 projected checks, 14 additional effective right rank checks, 11000 family arithmetic controls, triple comparison28220 formats/local gate27829/pass3882/allodd533/perfect915. Earlier original supported ranks 11/12, (9,9,11) at1013 rank889/891, at1009 full. We do not claim those earlier whole runs were repeated now. The present proof only counts the positive equal-floor regime; all 132/1183 extra cases in strict gate confirmed. Earlier broader easy-case arithmetic not relied on as a new theorem.
No floating-point tolerance or numerical rank. modrank.py uses only bounded exact integer GEMM accumulation, with mantissa bound checked. Archive includes actual source/logs and dependencies, no generated large matrices. Compact repo arithmetic scripts are transcriptions with route-specific imports; no post-publication replay claimed. No Lean, official submission, full local repo guard, or complete target proof.
