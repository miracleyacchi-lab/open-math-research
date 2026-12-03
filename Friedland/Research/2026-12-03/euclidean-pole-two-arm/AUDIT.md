# Executed audit — 2026-12-03
NumPy 2.3.5; int64 exact modular arithmetic at primes 1009 and 1013 (products reduced below overflow bound). No floating rank tests. Local lean/lake not installed; no new formal verification. Complete local ZIP FRIEDLAND_EUCLIDEAN_POLE_20261203.zip SHA256 14ac07bd5382954f49ed5ee91ef0690cc52ba49e7849e8687e022de763fe3fbe, CRC and all manifest hashes verified.
Local executed file SHA256:
verify.py cd5255cb5e8a07039957c76b066cbf711cb5deca32410f5fb2fd8b514d5f50a4
rounded.py 7ed3d7b4b31a52d8bc7d06d358da01923a83e5ef5526b21b3c9ef3e1a4c78b82
audit.log 4fd41f65d6c78a1947c0fa348e4c92fd21aaa251168c8dfe14ddfb6568ed3d9c
rounded.log c23dd1c3bfb61eb94b4a7ae8c140029975321d1e4274c0aa513f1a7e5985bae8
The repository rounded.py reproduces the unequal recursion and all-regime tests using the two exact helpers extracted from verify.py. Repository helper is not the entire local square replay script. Complete originals and both raw logs are in the ZIP.

Observed executed results (each prime independently):
- 225 square reduced matrices, max eta=21; 9 original square matrices; 4 original exact rectangular matrices; 5 deliberately singular original-vs-reduced corank comparisons.
- 4096 unequal reduced matrices, max eta=12; 19 original rounded matrices; 590 all-count-regime random tests (up to 3 deterministic seeds; accepted only exact target rank); 6 original local derivatives.
- Both scripts printed ALL_CHECKS_PASSED. Total 450 square-reduced, 8192 unequal-reduced, 26 exact square/rectangular original, 38 rounded original, 10 singular comparisons, 1180 regime tests, 12 local full derivatives. These counts are test executions, not disjoint new conjecture cases.

Selected actual rounded outputs (same ranks at both primes):
(a,U,T,p,q)=(3,3,5,7,4) (45,41) rank41; q5 (45,46) rank45
(3,7,5,7,11) (105,104) rank104; q12 (105,109) rank105
(3,4,11,16,6) (132,130) rank130; q7 (132,141) rank132
(4,5,7,10,12) (140,134) rank134; q13 (140,141) rank140
(4,7,11,26,11) (308,303) rank303; q12 (308,314) rank308
(5,8,13,33,19) (520,511) rank511; q20 (520,524) rank520
(6,5,12,44,11) (360,352) rank352; q12 (360,364) rank360.
Actual local derivatives (a,b,T,p,R), both primes seed 0:
(4,5,7,10,10) (140,160) rank140
(4,6,7,10,13) (168,191) rank168
(4,9,7,10,21) (252,277) rank252
(4,12,7,10,28) (336,356) rank336
(5,8,11,16,24) (440,472) rank440
(5,9,11,16,28) (495,532) rank495.
Exploratory Cauchy-only specialization fails e.g. l=3,k=2 rank5/6, l=5,k=2 rank9/10 over GF1009. It is discarded, not a counterexample to the full two-arm theorem. Full proof uses two independent pole terms. No result inferred by extrapolating finite tests.
