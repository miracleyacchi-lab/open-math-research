# Fixed proof dependencies and source audit
Repository miracleyacchi-lab/open-math-research; initial head 1761405efac001dc7818bc64ce7bf366b4f12cd6, shared ledger blob 1e92cfb855c369ed35e0cc037ac162230c41808a, proof trace blob 8f15d2de39a4386e4198dd658df8d94817a55c4b; all retrieved from main. Checked latest recent commit list and relevant ledger sections; not an exhaustive independent audit of all prior manuscripts.

- RR-1: https://github.com/miracleyacchi-lab/open-math-research/blob/36da8205b115e573f4f531345785ef602cdefafa/Friedland/Workstreams/RECT-H3/2026-12-15/receiver-rectangle-scalar-elimination/PROOF.md (blob 8a3d6a6b3fe627366a5bada954baf2e32a231bcf) §§1,4; actual scalar owner quotient and t=2.
- G1–G4 / G3R: https://github.com/miracleyacchi-lab/open-math-research/blob/5da9867da2d853222c20f3de843879d1c4f4e7ac/Friedland/Workstreams/RECT-H3/2026-12-15/star-boundary-routing/PROOF.md (blob ed2afe34ad703e974acc605a278fad5f65e5e014) §§1,2,3,6. Local SHA256 manifest validated prior to use. RT-1 literal normalized tangent arm difference is rederived in G5, with previous reference from G1–G4 dependency DAG.
- G7 derives exact ordered-star cost and relies only on fixed-rank incidence arithmetic of G1 for generic rank conclusions.
- G5 depends on RR-1, G1, G3 (divisible case and arithmetic), G7 (or G1 exact small star costs); independently gives nondivisible t=3.
- G6 depends on G3, G3R and G2, G5 for t=3; modifies G3's sharing schedule and removes parity gate.
- Official theorem reopened: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; Friedland https://arxiv.org/abs/0805.3777 ; Abo–Ottaviani–Peterson https://arxiv.org/abs/math/0607191. Original strict domain and prescribed finite-grid target retained. No dependence on H2.
