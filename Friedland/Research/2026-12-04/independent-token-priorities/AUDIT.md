# Independent priority audit — 2026-12-04

Target Arxiv.0805.3777.isGenericRank_of_le_critical. M/C only; full geometric Lean and official submission not done. Fifteen (a,d,H) layouts were constructed, all row-capacity and assignment checks performed. GF(1009), GF(1013), 156 local row-prime checks and 156 transpose checks, 12 literal full Jacobian/selected weighted coupled/assigned leading systems full (6 formats x 2 primes), one retry on (6,6,20), GF1009. Initial a13,d4,H2 failed arithmetic premise, replaced by a17; no failed valid-premise proof instance. Local Lean/lake unavailable. Positive tau^(k+1) used in final verification. No claim of independent novelty relative to literature or all prior proofs.

Raw results:
a,d,H | format | local per prime | direct full rank per prime
4,2,2 | 4,4,6 |4|96
5,3,2 | 5,5,12 |5|300
6,4,2 | 6,6,20 |6|720
8,2,2 | 8,4,10 |8|320
10,3,2 | 10,5,19 |10|950
9,3,2 | 9,5,18 |9|810
12,4,2 |12,6,32|12|not run
17,4,2 |17,6,42|3|not run
25,4,2 |25,6,58|3|not run
40,4,3 |40,7,60|3|not run
41,4,3 |41,7,61|3|not run
48,5,3 |48,8,90|3|not run
64,6,4 |64,10,108|3|not run
18,2,3 |18,5,14|3|not run
43,3,4 |43,7,36|3|not run

Full local reproducibility archive FRIEDLAND_INDEPENDENT_PRIORITY_20261204.zip SHA256 876dec3247dd9d3ce09725bf28507f8b48736633ae53a3479fd2b28ff02c03b8. Detailed local proof SHA256 f380de18ba9bd5895f6506110132f3722a97c63230ed18354758b4948eaa5d10; verify.py 405fc43f74827673def73ef680f6e37cadb7a4bf28f4704aad7b408d4f469f79; verify.log 357c7274942ece87dffc21a2e99c70527a547a3b41937a3523643210fe25809d; Lean SHA256 dc066c164af5048af378d52b1a25f227a28300382dd9cefca1b0f46d5f8dae02. Repo PROOF.md is shorter than local detailed version. No old-repository writes. 
