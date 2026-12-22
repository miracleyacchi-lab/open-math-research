# Native (5,5,6;11) point, P8→P9

RectangularH3.FirstAxis556.grid_5_5_6_2113 : GridSpan 5 5 6 11.
Strict 2.615s/2589944 KiB, audit 1.684s/2553328 KiB, K 4.444s/2258248 KiB. Standard three axioms only. Source 6e5ba592b051642a33ab923258e3416fac58640d8da797945e560670da88c9e6, object 98b3212c077ec9205d12d4959a8c5f83993f439f70d9d2cc63880273b75ee02d.

Verified actual P8 Strict ∧ Scope ∧ Cap at (5,5,6), not inferred from a numeric witness. Literal seed inputs plus direct ZMod5 response right inverse checked in Lean and separately in leanchecker. 150 tensor rows and 176 packed response input rows, split in 11 accepted groups. Their strict/audit/independent sums were 48.684/18.522/53.307s respectively (not wall time and excluding other stages and shared lock events). Literal data source 507fd844153956553fe1806f001e2146de991f3968857116f3429d82c86d2f2c. Python seed 1/2/3 rank150 and max carry109 constitute generator evidence only, with Lean acceptance independently supplied by all groups. General r≤24 sparse packing theorem checked separately.

RectangularH3.Backwards107.official_after_first_axis_556_2113 :
  H3Exact ↔ Ends scopeAfterFirstAxis5562113

This is the native P9 cut after scopeAfterEvenT2Shift2113. The hit is exactly (a,b,c)=(5,5,6). The exact P8 nonempty witness and exclusion at P9 are proven by first_axis_556_nonempty_cut2113. Same object native and fresh: bde41d470d7278b5bec94451de2f712a9001a75e00383cdbd43f1bc7654afd2c, source ab460d5818a2254eb56d698a015bf0a788aeabb3a0d310b4550d80ae6255bbb7. Fresh strict 2.398s/3416652 KiB, audit 2.247s/3379460 KiB, K 2.906s/3063548 KiB. Standard three axioms only.

Twenty new paired providers; 6744 main files and 11715 companion files, with no bare Lean or unresolved headers. Actual closure graph SHA256 f48f256f8033ec102128c32f5567e142ac06b0e1df163e43e98eda2522a03d3b. Exact delta ../H3-FirstAxis556-2113-ExactDelta.tar.gz. No reruns of previous accepted objects.
