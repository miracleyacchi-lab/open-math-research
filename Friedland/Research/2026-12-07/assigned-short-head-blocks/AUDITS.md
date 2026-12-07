# Executed local audits (2026-12-07)

Commands: OPENBLAS_NUM_THREADS=1 python -u verify.py; same overlap.py; OPENBLAS_NUM_THREADS=1 python complete_arithmetic.py.

Actual generalized head matrix verification, summarized from full stdout:
p=1009 and p=1013, both:
a,m,K | matrix shape | rank | basis retries | trial
10,36,2 | 140x140 | 140 | 0 | 0
12,70,2 | 276x276 | 276 | 0 | 0
14,78,3 | 462x462 | 462 | 0 | 0
16,124,3 | 738x736 | 736 | 0 | 0
10,32,3 | 186x130 | 130 | 0 | 0
12,53,3 | 312x264 | 264 | 0 | 0
14,74,4 | 584x448 | 448 | 0 | 0
16,103,4 | 816x720 | 720 | 0 | 0
ALL_GENERAL_HEAD_CHECKS_PASS

Exact stdout from overlap.py:
LOCAL_PAIR_PASS 1009 checks 316 overlap_checks 168 retries 4
LOCAL_PAIR_PASS 1013 checks 316 overlap_checks 168 retries 7

Exact stdout from complete_arithmetic.py:
COMPLETE_PLATEAU_PLANS 62498 pooled 35304 short_or_exact 27194
d4..500 extra formats compared to prior small-K theorem 637057 high K formats 127724
a 10 previous 76 complete new tail 32
a 12 previous 145 complete new tail 53
a 14 previous 120 complete new tail 74
a 16 previous 189 complete new tail 103
a 18 previous 184 complete new tail 132
a 20 previous 261 complete new tail 169
a 26 previous 363 complete new tail 296
a 32 previous 585 complete new tail 463
a 50 previous 1286 complete new tail 1172
a 100 previous 5171 complete new tail 4849
a 200 previous 20320 complete new tail 19699
a 1000 previous 501520 complete new tail 498499
ALL_COMPLETE_ARITHMETIC_PASS

Local SHA256:
52c62b2b746337b834f69ebdef4348a5cde003506bb9739c2dc094764800c57e arithmetic.py
72516999d1d72f8c07a6721a4a89db535c57d3d5e2b481244d6f30bc3b9a590f verify.py
643f8567cb78c02b7e98f987fc9368b441ee4c5d7f06bf3c0357f546c872bef4 verify.log
c2387dc56af582a31b5f19e01e4635971ea6909f38dbae77de58b51aa3c67616 overlap.py
441590a6454cf434b7bc3c57f0064bbd103c525ab1dc5e8bd66684b07504a577 overlap.log
ff7dc9e4224c80d30e031acceb6dea3ec5f6d4b780aebd2027db92e225e2871c complete_arithmetic.py
da8c36291c8953dcc0d3b11d8c0705e5c7504dc2502df9fc06bc58c2e16e3e55 complete_arithmetic.log

No full dense original Jacobian, no Lean/lake. Comparison counts refer only to earlier small-K theorem, not all earlier research or literature. General proof independent of arithmetic scans.
