# Executed exact checks, 2026-12-11 JST
Original explicit frame.py: e=4..10, square cores and asymmetric strips; extra profiles (4,5,10),(4,10,5),(4,8,9),(5,9,10),(6,10,12),(7,12,13),(8,14,15),(4,6,6). Total22 profiles,44 profile-prime checks at GF1009/1013,162 base/midpoint/floor/ceil prefix ranks, all match. No random coefficients or retries in this symbolic construction. Largest test (8,14,15) rank1680, both primes.
three_frame.py (fixed integer PCG64 factors, seed0):
 b kind | prefix counts | exact ranks at both primes
 3 1 |0,5|12,27
 6 0 |0,4,5|40,52,54
 7 0 |0,6,7|44,62,63
 8 0 |0,8|48,72
 4 0 |0,1,2|32,34,36 (naive expected at E1=35; skew obstruction)
 5 0 |0,3|36,44 (naive expected at E3=45; skew obstruction).
Four required template types,8 prime profiles; four additional prime profiles showing earlier exceptions. No rank-dependent reseeding.
check_original.py actual original tangent matrices at GF1009 and GF1013: (3,12,14;r19)504, (3,14,16;r22)672, (3,17,20;r27)1020, (3,20,24;r32)1440, (5,5,12;r15)300, (7,7,30;r35)1470, (8,8,42;r48)2688, (9,9,56;r63)4536. All16 full.
family_arithmetic.py: e4..100,k1..5,20 b choices,9700/9700 controls. Proof independent of this range.
pure23.py: b>=6. Old baseline = previous four named rank-cap gates + prior degree exclusions. b<=300 total44250 old34706 pure880 combined34709 improved4019. b<=600 total178500 old135809 pure1780 combined135812 improved18557. New zero examples (12,14;r19),(14,16;r22),(17,20;r27). Brute Q minimization independently checks the closed-form optimum for every b<=100. Perfect family arithmetic1000/1000. Counts not all-history new coverage. All current checks exact modular or integer arithmetic; prior modrank.py uses bounded exact integer accumulation (no numeric tolerance).
Actual source and logs retained in chat archive. Compact repository source below reproduces constructions; no second execution after publication claimed. No Lean, official checker/submission or full repository guard.
