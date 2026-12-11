# Actual verification (2026-12-11 JST)
Self-contained archive friedland_defect_completion_20261211.zip, 21493 bytes, 25 files, CRC test passed; SHA256 4b9cb98308606bf2fcf9f7ed3dedae5e660320206a3b22b8d66cc6d015a655f7.
H2 arithmetic (old ONLY four named gates, not all prior research):
 b<=300 total44252 old34703 gcd34708 degree34708; gcd improves544, degree further improves53 cap values.
 b<=600 total178502 old135799 gcd135810 degree135811; gcd improves2665, degree further improves344 cap values.
 Additional examples (b,c,r;B,G): (55,67,90;5,15), (65,77,105;35,105), (112,130,180;20,60), (118,145,195;5,15), (224,311,390;2,6), (301,419,525;7,21), (308,355,495;55,165), (320,445,558;10,6), (341,473,594;11,33), (527,730,918;34,102), (560,775,975;25,75), (590,925,1080;20,30). The (320,445) gcd leaves possible6 but degree constraints exclude it. Arithmetic replay after dependency import change identical.
Actual two-shift conic-jet controls, both GF1009/1013:
(b,c,r) cross rank, columns, combined rank, specialized defect:
(55,67,90)785,880,875,5
(65,77,105)1085,1225,1190,35
(112,130,180)3320,3520,3500,20
(118,145,195)3695,3895,3890,5.
All actual PA=PDA=QB=QDB=0, maximal stacked ranks, literal two shifts verified. These are positive SPECIALIZED defects, not original generic defect; the earlier primitive divisor gives the original full rank.
negative_barrier.py: 2992 exact ranks; 1920 n>6 saturation cases. Initial run failed on (4,1,5,1009) due to reversed order of the reciprocal Taylor coefficients in Horner evaluation; fixed then completed. No rank-dependent retries.
five_block.py 6 7 8 9: for each T 26 local template types, 52 prime-level checks of base and endpoint prefixes, no nonmaximal samples. Replayed all 104 types after packaging, same successes. Tile-specific ranks/logs included in ZIP. Seed 0 throughout.
family_original.py, both GF1009 and GF1013 original tangent ranks:
(6,6,20;24)720/720
(6,11,40;48)2640/2640
(7,10,35;49)2450/2450
(8,9,30;48)2160/2160
(9,13,45;81)5265/5265.
4000 exact arithmetic family controls. No full huge original H2 tangent matrix.
H3 old restricted comparison (5<=a<=24,b<=40,c<=3b): total28220, old and new pure5413 each, after primitive exclusions6127 each; 714 positive caps excluded. ZERO new pure from five-block there.
Wide comparison (5<=a<=16,b<=25,c<=12b, strict): total23419, pure234 5123, pure2345 6510 (+1387, perfect+40), combined old5938,new7367. Wide replay identical. Positive cap is from chosen minimum-ceiling-cost partition, not claimed minimum across every partition. Counts relative to stated pure supports and arithmetic exclusions only, no overall conjecture percentage.
Exact integer modular elimination; rank routine can use bounded exact integer GEMM accumulation with mantissa bound (no numerical tolerance). All scripts and logs in archive, with SHA256SUMS. No Lean, official checker/submission, full repository guards or proof of either whole target.
