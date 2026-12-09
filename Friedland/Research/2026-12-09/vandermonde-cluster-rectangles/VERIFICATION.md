# Exact executed controls (completed prefix, not extrapolated)
Python NumPy int64 exact modular elimination; fixed deterministic factors, GF1009 and GF1013. Source node2.py copied from executed script; check.py is compact extraction of the identical four linear-algebra functions from the exploratory script; no claim the published extraction was independently rerun. Original execution hashes (SHA256):
 check.py b21c289c5e531a184e98cd257d630c309ef6d3dbfbed4bdc97cffa1b02c43653
 node2.py 7c8b9dafaaf8c9723e6d8004d4b38ac2652cce609553af5ac6c31a2dec19342d
 certificate.py f3e8d2285d660c8c1fe1811a12f861fa214a407ffcec4a5f992f3d898491df70
 pair_controls.py e965a4e1f93e84be123168df7ba9aa1505e7959db658d3f6f8f7be023bd13290
 completed certificate.log ccd550f15660de1765de697ab8cbe03c4d4d1e24e05b34dfa89638889753b749
 Reproduce with OPENBLAS_NUM_THREADS=1 python -u certificate.py ; large cases can be separated by a,s,n, no need to commit generated matrices.
 
Completed prefix of certificate.py: 98 profiles, 97 pass at least one prime, 1 fails both. Execution timed out before completing subsequent a6,s9 and a7 cases. Table: each n in the closed interval passes unless marked exception.
 a s n_min n_max exception
 3 3 3 5 none
 3 4 4 7 none
 4 4 3 5 none
 4 5 4 7 none
 4 6 5 9 none
 4 7 6 11 none
 4 8 7 13 none
 4 9 8 15 none
 4 10 9 17 none
 4 11 10 19 none
 4 12 11 21 n12
 5 5 3 5 none
 5 6 4 7 none
 5 7 5 9 none
 5 8 5 9 none
 6 6 3 5 none
 6 7 3 5 none
 6 8 5 9 none
 
Single-prime derivative failures (first reported in each failed run), even where other prime succeeds:
 4 7 10 p1009 edge2,8 rank1
 4 8 9 p1009 edge5,8 rank1
 4 8 11 p1013 edge6,10 rank1
 4 9 12 p1013 edge2,7 rank1
 4 10 14 p1013 edge5,6 rank1
 4 10 17 p1009 edge13,12 rank1
 4 11 12 p1009 edge4,3 rank1
 4 11 19 p1013 edge12,7 rank1
 4 12 12 p1009 edge11,4 rank1; p1013 edge11,7 rank1 (both fail)
 4 12 13 p1009 edge9,4 rank1
 4 12 14 p1013 edge11,6 rank1
 4 12 17 p1009 edge16,1 rank1
 4 12 19 p1013 edge9,16 rank1.
 
Free y pair controls for analytic theorem A: both primes pass a=3,...,16, a17 passes p1009 with 14/14 receiver, p1013 local kernel dimension9 vs required7 at plane1. Timed out before a18-20 results. The theorem is symbolic and does not depend on these controls.
 Initial linear-y node template had insufficient outgoing obstruction rank (e.g. a4,s3 only1 per plane instead of2), replaced with quadratic template; quadratic a3,s>=5 and several a>=7 larger gaps still fail. E.g. a3,s5,n7 receiver28/42 at both primes; a4,s4,n3 with quadratic succeeds12/12, with linear fails6/12; a6,s8,n4 quadratic44/48, size5 succeeds60/60. These are individual construction or specialization failures, not upper bounds on the conjecture. No further resampling on a failed profile. Original entire-tangent matrix NOT independently replayed in this turn; cluster checks are exact rational rank certificates via established rank upper bounds and the proved gluing. No local Lean/lake.
