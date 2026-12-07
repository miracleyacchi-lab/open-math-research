# Executed exact audits
Local command: OPENBLAS_NUM_THREADS=1 python -u reserved.py 4,1 6,2 7,2 11,4 12,5
RESERVED_ACTUAL_POLE_PASS 10007 a,m,K 10 76 1 R,q 1 2 primary 140 secondary 4 core 6 total 150 retries 0
RESERVED_ACTUAL_POLE_PASS 10007 a,m,K 14 120 2 R,q 2 2 primary 448 secondary 8 core 20 total 476 retries 1
RESERVED_ACTUAL_POLE_PASS 10007 a,m,K 16 189 2 R,q 3 6 primary 704 secondary 24 core 24 total 752 retries 0
RESERVED_ACTUAL_POLE_PASS 10007 a,m,K 24 352 4 R,q 5 5 primary 2688 secondary 40 core 80 total 2808 retries 0
RESERVED_ACTUAL_POLE_PASS 10007 a,m,K 26 363 5 R,q 9 13 primary 3380 secondary 130 core 104 total 3614 retries 0
RESERVED_ACTUAL_POLE_PASS 10009 a,m,K 10 76 1 R,q 1 2 primary 140 secondary 4 core 6 total 150 retries 0
RESERVED_ACTUAL_POLE_PASS 10009 a,m,K 14 120 2 R,q 2 2 primary 448 secondary 8 core 20 total 476 retries 0
RESERVED_ACTUAL_POLE_PASS 10009 a,m,K 16 189 2 R,q 3 6 primary 704 secondary 24 core 24 total 752 retries 1
RESERVED_ACTUAL_POLE_PASS 10009 a,m,K 24 352 4 R,q 5 5 primary 2688 secondary 40 core 80 total 2808 retries 0
RESERVED_ACTUAL_POLE_PASS 10009 a,m,K 26 363 5 R,q 9 13 primary 3380 secondary 130 core 104 total 3614 retries 1
ALL_RESERVED_ACTUAL_POLE_AUDITS_PASS

Local arithmetic/full_plateaus.py, recombined as full_plateaus.py here (same logic, not byte-identical source):
d=4..500 all 1<=K<=floor((d-2)/2) 62001 {'short': 27194, 'reserved': 34807}
d=4..99 K>=2, against union prior Theorem B + balanced old kernel bound {'plateaus': 2256, 'old_whole': 740, 'new_whole': 2256, 'extra_whole': 1516, 'extra_widths': 14657}
a 10 Kmax 1 old K1 threshold 76 new tail 76
a 12 Kmax 1 old K1 threshold 145 new tail 145
a 14 Kmax 2 old K1 threshold 246 new tail 120
a 16 Kmax 2 old K1 threshold 385 new tail 189
a 18 Kmax 3 old K1 threshold 568 new tail 184
a 20 Kmax 3 old K1 threshold 801 new tail 261
a 26 Kmax 5 old K1 threshold 1860 new tail 363
a 32 Kmax 6 old K1 threshold 3585 new tail 585
a 50 Kmax 11 old K1 threshold 14376 new tail 1286
a 100 Kmax 23 old K1 threshold 120001 new tail 5171
a 200 Kmax 48 old K1 threshold 980001 new tail 20320
a 1000 Kmax 248 old K1 threshold 124500001 new tail 501520
ALL_FULL_PLATEAU_ARITHMETIC_PASS

Intermediate enlarged-kernel criterion alone (with old Theorem B union) on d4..99 K2..floor(d/2): 2352 plateaus, old whole 740, new whole 878, additional 138 complete intervals and 3294 widths relative to that comparison. Main reserved theorem stronger on its K range. All counts are comparisons against specified prior sufficient criteria, not union of all prior research/literature. The finite-field audits use literal common tail difference/inverse-basis pole formulas and core ranks, NOT full unscaled dense original Jacobians. No local Lean/lake.