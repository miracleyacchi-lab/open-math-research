# Exact local execution, 2026-12-11 JST
laurent_gate.py: total 44252, prior standalone free-pole/third-arrow gate 34099, new gate 19227, union34515, +416 relative to that one old gate, d0 outside two gates221. Family 3000/3000. A first exploratory full recursive bridge extension made no change in that finite comparison; not claimed as progress.
check_laurent.py: actual conic jet at both GF1009 and GF1013, columns/full rank:
(b,c,r,s,m) cross rank, joint rank
(11,15,19,4,1) 32,33/33
(19,28,34,5,2) 88,88/88
(22,30,38,4,1) 128,132/132
(23,38,43,8,5) 99,99/99
(26,44,49,9,6) 115,117/117
(30,43,53,5,1) 230,231/231
(34,53,62,6,3) 252,264/264
(37,50,64,4,1) 360,360/360
(105,145,182,4,1) 2849,3024/3024.
Actual projected basis comparisons: 44. All coefficient-functional independence checks pass. Actual triangular extrapolation checks at (11,15),(19,28),(23,38),(30,43),(34,53),(37,50): 228 coefficients across two primes, all equal.
plane_axes.py arithmetic: 29700 total, axis0 757, axis1 558, axis2 1265, any2289, any_not_axis0 1532, odd family226.
Literal full supported tensor controls (format, split axis [0-based], predicted defect): (4,5,6),0,0; (4,5,6),2,0; (4,6,9),1,4; (5,5,6),2,4; (5,7,8),2,0; (5,9,18),2,0; (7,9,28),2,0; (5,6,8),1,0; (6,6,10),1,0; (6,6,10),2,12; (5,8,10),1,0; (6,8,14),2,16. At both GF1009 and GF1013 all match except (7,9,28),2 at1009 has defect7. At1013 it is full. First strict-equality run stopped there; second run preserves seed and records nonmaximal rank. No mathematical counterexample. All 12 profiles have at least one exact rank witness.
Original executed scripts and logs retained in the chat ZIP; compact repo arithmetic files transcribed with adjusted import paths (not independently rerun after publication). No claim of original giant Jacobian replay, new Lean acceptance or full target proof.
