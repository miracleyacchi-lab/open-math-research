# Ledger record — even-run gap theorem (2026-12-02)

Publication confirmed; this copy is retained for provenance, not to append twice.
Marker: `<!-- erdos1052-gap-automaton-20261202 -->`.
Starting ledger blob: c1afebdcb53889ae366875408f7f3088174d3a85.
Latest fetched before update: 2295e70c7bcad5ec9205be95cbd3ac1c6ca9f5f1.
Ledger commit: 2288ed5785e4c4727b9c6e5772d91588463a0de2; new blob a64e9a7172ad8fff70358d34982fbbcc2bf7e59d.
Index commit: 7a2d0d30a1c09fe7446a191dc42704ea8cd66279.
Report commit: 63e51d8e9925c13371d00716bf34777b899c5499; readback blob 420c759e4934dc1e6c7677aa5db988fb2b743cdd.
Standalone verifier commit: 4ab865ef5c956ef7f244d44133fb13282a9f38ae; readback blob 2d3a3f5389dc6563fd084d8980fa915cf0c22681 equals local executed source.

M: In inherited odd-e charged one-leaf scope, for D=5^T, k=bit_length(D), g_T<=k+F_(k+3). Proof via even-length internal one-runs in binary carry words, exact count and injection. Thus s=O(5^(alpha W)), alpha=log2(phi), and a=O(5^(alpha X)) if L2=3. Neither g_T=O(T) nor X bounded proved.
C: two exact interval partitions agree for T=2..16; W<=16 implies s<=1883. All 752 finite candidates independently classified (421 mod3,330 composite,1 local survivor a=22 excluded by exact global balance). Prior 428 cases included, 324 additional. W>=17 if charged one leaf, X>=18 if L2=3 under odd e. All source and log reproduction passed. See README.md for full details and limitations.
P: Lean/lake absent; two uncompiled arithmetic candidates. No new kernel/axiom audit. O: general H2, R2 children, multi-leaf and variable X; even e not covered. No target or lease change. Full local archive not pushed; published report and standalone verifier, ledger and index updated.
