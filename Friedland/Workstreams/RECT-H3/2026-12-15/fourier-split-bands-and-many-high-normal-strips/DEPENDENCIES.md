# Dependencies and scope

Latest main checked at 4ab2407dd88935c0592a5a58dbf9707c5149ca9a; the shared Friedland ledger and proof trace read. Official [rectangular H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3), original [Friedland](https://arxiv.org/abs/0805.3777).

- The actual eigenbasis graph technique and Gale-to-tangent correspondence follow the pinned normal graph in Friedland/Research/2026-12-04/multiple-cut-gale/PROOF.md (blob ce60231807e53e197fd3cd7c1a4c71a4fe1a6fe1), and Fourier high-normal family at 4ab2407dd88935c0592a5a58dbf9707c5149ca9a. This packet proves the mixed equations and their normalized rank conditions explicitly. It does not invoke the small-normal rank theorem outside its dimension range.
- ALL_WIDE is an independent one-mixed-row case; FOURIER_STRIP uses its regularization for k=1 and spells out the q-mixed actual pair count. SPLIT_BANDS uses that same normalized span with a different integer and Fourier placement proof. MANY_STRIPS proves its own k>1 normalization and capacity.
- Standard nonzero actual tangent minor interpolation gives the integer-grid witness as in the previous packets. No Lean/external referee/official validation.
