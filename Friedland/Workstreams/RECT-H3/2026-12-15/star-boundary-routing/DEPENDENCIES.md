# Proof dependency record (immutable inputs)
Target: Left to Solve RECT-H3, Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3, https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 . Original strict domain and bounded integer grid are retained.

Repository: miracleyacchi-lab/open-math-research. Baseline shared ledger commit f2c7db8b316b51bb18a612d8ef2c62ce8078c3cf, ledger blob 4d00a6fca3302cf10ae1b2b7a93cf784effdc02d verified via GitHub retrieval at start. Latest inspected parallel H3 commit 402a5cfa0634d19d3fa939d119bc91af695eef16 (separate Gale three-strata/rank-four exclusion, read; NOT depended on).
 
## Direct mathematical prerequisites
- RR-1 (notation, scalar common radial quotient and full rectangle codimension; affine receiver interpolation; E=2L-2): [receiver-rectangle-scalar-elimination/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/36da8205b115e573f4f531345785ef602cdefafa/Friedland/Workstreams/RECT-H3/2026-12-15/receiver-rectangle-scalar-elimination/PROOF.md), commit 36da8205b115e573f4f531345785ef602cdefafa, blob 8a3d6a6b3fe627366a5bada954baf2e32a231bcf, §§1,3,4. The exact rank-one radial evaluation statement is elementary from spanning by simple tensors; G1 rederives rectangle cost.
- RT-1 (literal outgoing leading stars as normalized row consequences, common generic opens and finite grid): [h3_heterogeneous/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ac26f516dce0859b2ed236b97c3de9f6d424fdb4/Friedland/Workstreams/RECT-H3/2026-12-15/chat-research-archive/h3_heterogeneous/PROOF.md), commit ac26f516dce0859b2ed236b97c3de9f6d424fdb4, blob f7bf5b808cf290d5b7c04e0509ad2019969a9912, §3 and component-labelled extension. Only the literal routing step is used, not its local marked-column/rank theorem.
- BR-1 (prior clean-bridge degeneration principle): [h3_odd_bridge/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/b8e62a6dc96922f90299f6fd62f9cb57235e8f7c/Friedland/Workstreams/RECT-H3/2026-12-15/chat-research-archive/h3_odd_bridge/PROOF.md), commit b8e62a6dc96922f90299f6fd62f9cb57235e8f7c, blob f9f3edba35b7270917e185d84d243280a2ac8249. G2 rederives normalized scalar bridge and DOES NOT use its previous packet width/mark gates.
- Sources checked: Friedland arXiv:0805.3777, https://arxiv.org/abs/0805.3777; Abo–Ottaviani–Peterson arXiv:math/0607191, https://arxiv.org/abs/math/0607191; official exact H3 link above. Generic incidence fiber-dimension/affine height and nonzero polynomial interpolation are standard prerequisites. No use of H2 results.

## Internal dependency DAG
RR-1 -> G1 (fixed rank arbitrary graph costs)
G1 + BR-1 -> G2 (clean normalized scalar shared-last-star bridge)
RR-1 + G1 + G2 -> G3 (arbitrary t equality layers, integral singleton occupancy)
G3 -> G3R (rounding relaxation in §6 when unused owner budget can be paid)
RR-1 + G1 + G2 + RT-1 -> G4 (entire E=2L-1 and E=2L layers).
G3 t=2 directly uses RR-1 §4. No implication to unrestricted H3 is claimed. Verification log and SHA256 file track exact content; numerical tests never stand in for the characteristic-zero arguments.
