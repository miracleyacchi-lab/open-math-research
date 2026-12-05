# Executed verification record (2026-12-06 JST)

These are exact final lines of the completed runs; full raw logs and SHA256 manifest are retained in the local research ZIP. Source files audit.cpp and verify.py are byte-for-byte read back with Git blob 61ad2eb52040ae2177ebf96f900b0da348a17056 and 90fcfc71a4fcc7f9d47460561916dc2cbdf5f208 respectively. The repository PROOF.md is a concise equivalent of the longer local proof (different bytes).

g++ -O3 -std=c++17 audit.cpp -o audit
./audit 7 10 20 1
range 7 10 20 compared 188 skipped 4 pair_enabled 1 zeros 21 33 33 improvements 117 2 newzeros 12 0 sums 3064 2084 2073

./audit 12 18 40 0
range 12 18 40 compared 2199 skipped 35 pair_enabled 0 zeros 88 180 180 improvements 1723 0 newzeros 92 0 sums 121930 85959 85959

./audit 12 18 40 1
NEW_MINIMAL_EXCLUDED 7 16 17 34 17 0
range 12 18 40 compared 2199 skipped 35 pair_enabled 1 zeros 88 180 181 improvements 1723 38 newzeros 92 1 sums 121930 85959 85648

python verify.py
SYMBOLIC PASS 10007 (3, 3, 3) 3 (1, 27, 72, 21, 36, 24)
SYMBOLIC PASS 10007 (3, 4, 4) 4 (1, 27, 96, 21, 36, 8)
SYMBOLIC PASS 10007 (3, 5, 5) 5 (1, 27, 120, 21, 36, 8)
SYMBOLIC PASS 10009 (3, 3, 3) 3 (1, 27, 72, 21, 36, 24)
SYMBOLIC PASS 10009 (3, 4, 4) 4 (1, 27, 96, 21, 36, 8)
SYMBOLIC PASS 10009 (3, 5, 5) 5 (1, 27, 120, 21, 36, 8)
PASS configs,rank inequalities,star additions,line degrees,degree-edge inequalities,saturated positive slices 40 1080 6960 126 216 280

Independent full original tangent rank witness using prior marked-slice-induction/verify.py:
rank_bits(bitrows((7,16,17),51,3,61206),3)
(7, 16, 17) r 51 GF3 seed 61206 rank 1904 ambient 1904

SHA256 of local files:
f2ebe05424f80fb45b721b92010e00150618431a6fde19be57f01ca63e7cb605  PROOF.md
93efb8e8bad6760250dbfe1c2c061fca344637ee94351e7a799671b0511fcb84  audit.cpp
2e5ab2c7de345a70443db9f10cb8c746d92b6612d608a7f872b76afc8435d337  verify.py
d56334854468fe1ea18224b5875b06ed45baf59caeb5927c3d6425c5e6437de4  prior.cpp
f59164211ffcfa64ccc3cef576040c2ed62ebbf8fbc7c83f625393ce448323d3  small.log
868b40500e93a29eed6ca3ac3ae69a1f55066882e7c2df7a3576182130f8de22  full_single.log
26ff096eb98ad5c10d8085222f9cb097203b75e4e93c83e7c5676cd05cbeea43  full_pair.log
3df7727171f71f4582f9108426ff096863d7d760e44d497b0cf8e5b15dba0483  verify.log
efc4471d88017821d7c6317f049a81f01a372ce21b10c96d3ce2ab299ad71845  witness.log
0d6a9001f1f26ab4deb058bf3dd6fa5ff15864c6a126e4fa895a366931111b86  ResearchVerification/Friedland/MixedSliceDegreeArithmetic.lean
a5e992acd49065bb71294253c238f2a29f2c278e506ae1fca2dd6e29a3346a20  REPRODUCE.md

All completed scans use exact integers. The 93 new zero conditional bounds exclude minimal counterexamples only and rely on prior paper inequalities and smaller-format ranks. This is not a count of new solved cases. 2018 of 2199 relaxed final profiles still allow positive corank. Original OPEN. No local Lean or lake; official checker not run. Initial main lookup succeeded and prior run47550781778/job145769745921 succeeded. Current helpers require matching push CI.
