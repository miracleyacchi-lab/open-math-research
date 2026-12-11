# Executed verification, 2026-12-11 JST
Archive friedland_general_mixed_stride_20261211.zip, 16324 bytes, 19 files, CRC test passed. SHA256 24753a4281d1847b60f71d7d1b35e276eab36df85b14b76a0bb475e29302a8bd.
Actual new negative gate comparisons (old = prior standalone free-pole/third-arrow, Laurent and strict mixed-4/5 gates only):
 b<=300: total44252 old34647 new11732 union34703 added56.
 b<=600: total178502 old134591 new60373 union135799 added1208.
Positive-only extension: new11544 and57958, no additional examples beyond old union. This is retained negative control, not success inflation.
Actual projected transfer+diag/full conic jet results identical at GF1009,1013, fixed deterministic integer factors without rank-based retries:
(b,c,r,s,d,n) | negative left prescription rank | transfer rank | reduced joint rank | full jet
(11,15,19,4,1,4) 2/2 1/1 2/2 33/33
(19,26,33,4,1,5) 3/3 3/3 3/3 95/95
(19,28,34,5,1,5) 3/3 2/2 2/2 88/88
(29,43,52,5,1,6) 4/4 5/5 5/5 204/204
(40,58,71,5,2,6) 4/4 3/3 5/5 405/405
(34,53,62,6,1,4) 4/4 2/2 14/14 264/264
(29,45,53,6,1,6) 4/4 2/2 2/2 185/185
(34,55,63,7,1,6) 4/4 3/3 6/6 235/235
(47,78,88,8,1,6) 4/4 6/6 6/6 408/408
(165,229,287,4,1,5) 21/21 87/87 364/364 NOT RUN (full)
(233,348,418,5,1,6) 28/28 68/68 462/462 NOT RUN (full).
All verified actual PA=PDA=QB=QDB=0, maximal stacked ranks, corrected disjoint stacked witness, literal base shifts and projected derivative on representative actual kernel basis vectors. 22 reduced checks and18 full jets. Actual right coefficient functional ranks 560/560;16 direct profiles,1224 scalar identities (all individual low-node weight coefficients). Family arithmetic2910/2910.
H3 pure supports: 28220 formats (5<=a<=24,b<=40,c<=3b with strict official bounds),3882 pass using2/3,5413 using2/3/4,+1531 including110 perfect. Admitted local sizes only. Exact original ranks at both primes: (5,5,12;r15)300,(5,6,15;r19)450,(5,6,16;r20)480,(5,9,24;r30)1080,(7,7,16;r28)784,(5,13,36;r45)2340. All12 full. 1000/1000 arithmetic of explicit denominator-four family.
Original source/log hashes:
verify.py 6b5c43febcc8a2fcf04a51c0213d5cd569afdaa22c9b737933265c4c3c17fdb1
verify.log 7782ca7c1e48fe1be000e073a847a18b31dd16ca47e387f25da620be5bf1304c
right_coefficients.py 97d84abee6b724e4d47f00f2af1b7fb3430281f098da85324b62c86d6b1c28de
right_coefficients.log d2331d47472a47f75612a1ffd1a3e8a6f196105998afa8e55bf4737a4f5313f2
extended_gate.py 8d8d432d1aec31bad47222f218ca2edbc3e1543a97801e1a1fac986d574ab2d5
extended_gate.log f271c1d2184e34bba90508233ec943f7c37cdf2fd00fbc46a9caa02d9cf6efc3
family_new.py f09849a54c16b4144bd5a9225b8670498149230faa854bf64fd40cfb7dd83c07
family_new.log a909bfe053c15700749e6c282b9cefd5bb798ad1075075593e73ba2d0dda76ca
planes4.py 0906bec15c782d7e73392d751af7009924970b1bba74845dccb412384d4013b3
planes4.log 2b05317cb4f441633e8ea72898c0c266789805d117d55172b964a68f042da0ba
check_planes4.py 25223d283b6df1ac844188d8d586ac5f580291e9567a8d28e4f61b780a6ee6fc
check_planes4.log 78028e612c8d1480828226c5e5397b41bbd6dec1e951f766e6de3730cf30a9f3
The archive includes prior arithmetic dependencies and actual execution source; only gate.py import path changed for self-contained replay. Compact repository code transcribed from executed scripts, not separately rerun. No Lean or official checker, full repo guards not executed.
