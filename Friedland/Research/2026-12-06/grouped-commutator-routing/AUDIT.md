# Executed checks
Run: OPENBLAS_NUM_THREADS=1 python -u verify.py; OPENBLAS_NUM_THREADS=1 python -u routing.py. NumPy int64, Numba modular elimination and independent modular RREF for Schur bases, SymPy primitive roots/primality. All final assertions passed.
Second jet: (format, r,p,base,g1,g2,literal):
(5,5,5) 10 1021 80 0 45 125
(6,6,6) 14 1009 180 30 6 216
(8,8,8) 24 1009 312 0 200 512
(5,8,9) 18 1009 342 0 18 360
(5,9,10) 21 1009 364 68 18 450
(6,8,10) 22 1013 412 50 18 480
(3,3,3) 4 1009 26 0 0 26
(3,5,5) 7 1009 70 4 0 74
Six earlier first-order failures repaired over the given fields, with independent literal full certificates; the second-order ranks themselves are modular (no first-order rational stability check). The last two are excluded controls. 
Grouped quotient: 18 t=0 and 32 critical configurations (16 formats at two primes), exact baseline rank and both literal eps=1,2 comparisons. 28 of 32 critical cases full, four excluded controls rank deficient by 1. Routing: 32 configurations at GF1009/1013, exact row ranks equal predictions, literal ranks >= bounds, 26/32 full. Arithmetic scan a=3..18,b<=25,c<=min(60,(a-1)(b-1)), excluding odd 3-square: 9164 forms, 679 sufficient, 324 largest-axis divisible. Not a new-ranks count or total coverage estimate. Initial slow runs timed out; partial log retained locally, not counted. 
Local SHA256 (full proof longer than concise remote):
PROOF.md e97a453d06eaca1e87f639d3163491591a17f98f50989b4ca2f0ba0712e77e0a
GroupedCommutatorArithmetic.lean c7de3a834ce64d5050b5bd96a608a400fb5323d60f4f3e2ffc65cd4b76708b39
verify.py e97ed2e49e19c9672baab480f09f81d36a931f17f251503a324043ed3772b231
verify.log 9bf78b875840b191b6e4ddef02a93f2a6800a29608853dd680615e94f10534a7
routing.py f90262c7ac5d5686138d8c47e07e3b87ffdf39d96c346293a0aeafaad3f642ac
routing.log 9fe87685552d5636bfb4263e85287fe91b280a5eb901cf95958ce848bedff2a5
Full raw logs in local archive. No Lean/lake locally. Previous cyclic arithmetic run47579335005 verified success; not a proof of the conjecture.
