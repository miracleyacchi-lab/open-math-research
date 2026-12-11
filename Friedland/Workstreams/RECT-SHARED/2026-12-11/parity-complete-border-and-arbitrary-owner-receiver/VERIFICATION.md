# Verification: executed in this turn
The literal K checks 26/26, original local tangent checks20/20 at 1009,1013; leading-pole group controls26/26 at 100003,100019,188 selected rows; constructive borders30/30 at1009,1013, and retained gadget rank15 at101; original critical-gap supported Jacobians22/22 at1009,1013; arithmetic H2 2997 and H3 1250. No rank-dependent retries in these checks. Exact profile lists and source/logs are in the verification archive (SHA-256 below).

The final wide-anchor run GF1009, original full-row tangent matrices, seeds fixed by 20261211+a*100000+b*100+s, NumPy default_rng, points loop drawing nonzero integers in [1,1008] separately for x,y,z. Exact modular Schur elimination, panel width96. Integer dot product bound (p-1)^2*inner_width<2^53; all nonnegative products and partial sums exact in binary64; convert to int64 before modulo, no numerical rank tolerance. 30 independent comparisons with scalar modular elimination passed. The exact seed table:
| a | b | c | r | seed | rank=rows |
|---|---|---|---|---|---|
|4|4|5|8|20661612|80|
|4|5|6|10|20661712|120|
|5|5|6|11|20761712|150|
|5|6|7|14|20761812|210|
|5|8|9|18|20762012|360|
|5|5|7|12|20761713|175|
|5|6|8|15|20761813|240|
|5|10|12|24|20762213|600|
|6|6|7|15|20861812|252|
|6|7|8|18|20861912|336|
|6|20|21|56|20863212|2520|
|6|21|22|59|20863312|2772|
|6|6|8|16|20861813|288|
|6|7|9|19|20861913|378|
|6|6|9|18|20861814|324|
|6|7|10|20|20861914|420|
|6|8|11|23|20862014|528|

Initial binary random probe failed on individual tuples (not generic rank obstructions); initial scalar GF1009 fallback passed ten before timing out at 6x20x21. Final blocked run passed all17. One streaming command was rejected by the runtime before execution; subsequent ordinary commands succeeded. Final wide run 13.4 seconds in observed runtime, not a user-facing estimate. No extrapolation of finite checks to unbounded parameters; induction proved in PROOF.md.
Archive friedland_rect_h2h3_verification.zip SHA256 33dd19b821dcf0df993fe351060cae03f2fbca1f849961695a0c5f46a8af2637 CRC verified. Exact scripts/logs in archive: check.py e7c2c14069441895eecf79fc46566f22f9e6ed3e50cf799b9952b84af3ef680c; check.log 00edd9bf5949f2c80e7efe4c84c9a96fcd4a7e81c2b7e27f08c6348a948b2634; fast_rank.py c70f808cad25177c97e12d29d40dde1e5ed82aef7de455d8314ce863490ee939; anchor_wide.py 25d9c0e718c7a5a6d10db2c17be66618dd9e83ef500c08afadcb096f4285190e; anchor_wide.log 091b1055579b0c94551025974c2beb3c24e9868a816670523f98d95804c002b4; leading_poles.py c30b279350b0eb5ad2ea3b078fc82e371fe943b824a4721b3a8d101306b68f8a; leading_poles.log 1df361a421f632e654dca0b686ed66704fea15ed62195325cc9422ab1a740e10. replay_anchors.py is a compact consolidation of the executed scripts, not separately executed after repository packaging. No Lean/official checker/submission, full archive reproof, or full local repository guards. Exact route and changed-file byte budgets, unique slug and expected-head nonforce atomic update checked.
