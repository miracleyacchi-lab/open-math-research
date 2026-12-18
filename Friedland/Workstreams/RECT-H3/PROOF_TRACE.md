# RECT-H3 reproducible proof trace

This is the persistent proof index and recording protocol for the rectangular H3 workstream. Read the [shared research ledger](../../LEDGER.md) (repository path Friedland/LEDGER.md; link below) and this index before each continuation. See [central ledger](../../LEDGER.md) and [official exact statement](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3).

## Recording protocol
1. At start, inspect the latest central ledger, this index, and directly relevant recent commits (including concurrent researchers). Preserve their commit/blob identifiers. Do not infer proof content from filenames.
2. Write an immutable dated research directory with exact theorem statement, assumptions, numbered lemmas and full derivations, status M (paper-level argument), C (finite check), O (open obstacle), dependency DAG with pinned proof versions, source links, runnable checks, logs and hashes. Distinguish paper proof from Lean/kernel verification and upstream acceptance. Record contrary examples and interrupted checks transparently.
3. Append a concise indexed entry to the central ledger and this index (or link a new dated entry), preserving all older material. Verify remote content by reread/hash; record the commit. If no access, disclose this and keep the pending entry, never claim saved without verification.
4. For the eventual complete theorem, assemble a topologically ordered dependency list with exact lemma names, assumptions and immutable source commits. Audit every implication against the official quantified statement and finite-grid bounds; remove all auxiliary unproved hypotheses; then verify Lean separately. Do not treat finite tests or counts as universal proof.

## Entries
- Existing archive: consult the shared ledger and dated RECT-H3 directories for prior work; no wholesale independent mathematical audit is asserted here.
- RR-1: [receiver rectangle scalar elimination](https://github.com/miracleyacchi-lab/open-math-research/blob/36da8205b115e573f4f531345785ef602cdefafa/Friedland/Workstreams/RECT-H3/2026-12-15/receiver-rectangle-scalar-elimination/PROOF.md) (fixed commit), including all strict E=2L-2.
- 2026-12-15, [G1–G4: arbitrary directed graph codimension, shared-star bridge, general t receiver equality layer under stated ownership conditions, and full E=2L−1 and E=2L](2026-12-15/star-boundary-routing/PROOF.md). [Dependencies](2026-12-15/star-boundary-routing/DEPENDENCIES.md), [theorem status](2026-12-15/star-boundary-routing/THEOREMS.json), [local ledger](2026-12-15/star-boundary-routing/LEDGER.md), [replay](2026-12-15/star-boundary-routing/REPLAY.md), [hashes](2026-12-15/star-boundary-routing/SHA256SUMS). Unrestricted H3 and unhandled ownership budgets remain open. No Lean claim.

- 2026-12-15, [G5–G7: complete E=3L−6 layer, parity-free rounded equality layers for all t satisfying the remaining budget, and exact ordered-star incidence cost](https://github.com/miracleyacchi-lab/open-math-research/blob/7487cd23cd5cc3c6a92f77f9b2be95b98531665f/Friedland/Workstreams/RECT-H3/2026-12-15/parity-free-star-routing/PROOF.md). [Dependencies](2026-12-15/parity-free-star-routing/DEPENDENCIES.md), [theorem status](2026-12-15/parity-free-star-routing/THEOREMS.json), [local ledger](2026-12-15/parity-free-star-routing/LEDGER.md), [replay and initial failed sample](2026-12-15/parity-free-star-routing/REPLAY.md), [hashes](2026-12-15/parity-free-star-routing/SHA256SUMS). Full H3 and budget failures for t>=4 remain open. No Lean or upstream acceptance. All 15 archive files read back equal at 7487cd23cd5cc3c6a92f77f9b2be95b98531665f.

- 2026-12-15, [G8–G9: proportional rank loss for all selected ordered stars and COMPLETE receiver equality layer for every integer t](https://github.com/miracleyacchi-lab/open-math-research/blob/c3e83c9c460b26b17a661e6ad15a8ae9e251a6df/Friedland/Workstreams/RECT-H3/2026-12-15/all-equality-layers/PROOF.md). All supplementary divisibility/parity/rounded budget restrictions removed on E=t(L-t+1). [Dependencies](2026-12-15/all-equality-layers/DEPENDENCIES.md), [theorem status](2026-12-15/all-equality-layers/THEOREMS.json), [local ledger](2026-12-15/all-equality-layers/LEDGER.md), [replay](2026-12-15/all-equality-layers/REPLAY.md), [hashes](2026-12-15/all-equality-layers/SHA256SUMS). All 16 files read back at c3e83c9c460b26b17a661e6ad15a8ae9e251a6df. General non-equality E, negative receiver kernel and global allocation remain OPEN; no Lean or upstream acceptance.

- 2026-12-15, [all strict equality layers, negative-budget transfer, and uniform Gale exclusions](2026-12-15/all-equality-and-negative-transfer/LEDGER.md). [Proof](2026-12-15/all-equality-and-negative-transfer/PROOF.md), [dependencies](2026-12-15/all-equality-and-negative-transfer/DEPENDENCIES.md), [replay](2026-12-15/all-equality-and-negative-transfer/REPLAY.md). An independent packing covers the same equality layers as G8–G9. Arbitrary non-equality layers and the unrestricted high-rank obstruction remain open.

- 2026-12-15, [non-equality routing and high-rank obstructions](2026-12-15/non-equality-routing-and-bounded-obstructions/LEDGER.md). Wide non-equality covers both parities under its dimension/capacity hypotheses, with additional cyclic and perfect allocations. The new dual-contact band excludes every Gale rank there; the general non-equality and high-rank routes remain open. [Dependencies](2026-12-15/non-equality-routing-and-bounded-obstructions/DEPENDENCIES.md) and [replay](2026-12-15/non-equality-routing-and-bounded-obstructions/REPLAY.md).


- 2026-12-15, [G10–G12: positive even residual band](https://github.com/miracleyacchi-lab/open-math-research/blob/68b3dc4ab9d5dc345d743c5a0b300e937b3f2e8a/Friedland/Workstreams/RECT-H3/2026-12-15/positive-even-residual-band/PROOF.md), 16<=t<=a, E=f(t)+d, even d in [6,2floor(t^2/16)]. [Dependencies](2026-12-15/positive-even-residual-band/DEPENDENCIES.md), [theorems](2026-12-15/positive-even-residual-band/THEOREMS.json), [replay](2026-12-15/positive-even-residual-band/REPLAY.md), [hashes](2026-12-15/positive-even-residual-band/SHA256SUMS), [local ledger](2026-12-15/positive-even-residual-band/LEDGER.md). All 10 files read back at 68b3dc4ab9d5dc345d743c5a0b300e937b3f2e8a.
- 2026-12-15, [G13–G14: direct rectangle bridge and positive odd residual band](https://github.com/miracleyacchi-lab/open-math-research/blob/31b8f65bc94677654f7935f3dcda31db91472f10/Friedland/Workstreams/RECT-H3/2026-12-15/positive-odd-residual-band/PROOF.md), 128<=t<=a, odd d in [7,2floor(t^2/16)]. [Dependencies](2026-12-15/positive-odd-residual-band/DEPENDENCIES.md), [theorems](2026-12-15/positive-odd-residual-band/THEOREMS.json), [replay](2026-12-15/positive-odd-residual-band/REPLAY.md), [hashes](2026-12-15/positive-odd-residual-band/SHA256SUMS), [local ledger](2026-12-15/positive-odd-residual-band/LEDGER.md). All 11 files read back at 31b8f65bc94677654f7935f3dcda31db91472f10. **Combined parity-free** for t>=128 and every integer d in [6,2floor(t^2/16)], no ownership remainder condition. General H3 still OPEN; no Lean or upstream acceptance. Other range coverage is not claimed disjoint from old proofs.


- 2026-12-15, [G15: d=1 and 4](https://github.com/miracleyacchi-lab/open-math-research/blob/2c004e4ff6a464bdb39025e0db3d2776125cb7fb/Friedland/Workstreams/RECT-H3/2026-12-15/small-positive-offsets/PROOF.md), [dependencies](2026-12-15/small-positive-offsets/DEPENDENCIES.md), [replay](2026-12-15/small-positive-offsets/REPLAY.md), [hashes](2026-12-15/small-positive-offsets/SHA256SUMS). All 12 files read back at 2c004e4ff6a464bdb39025e0db3d2776125cb7fb. Subsumed for t>=128 by next entry.
- 2026-12-15, [G16–G17: clean higher-weight bridge and complete small-offset range](https://github.com/miracleyacchi-lab/open-math-research/blob/f0c0a77baf5e5943e369d3eea4e787d7fd9039a7/Friedland/Workstreams/RECT-H3/2026-12-15/all-small-positive-offsets/PROOF.md), t>=128 and 1<=d<=t-1, extends G15 and closes d=2,3,5. [Dependencies](2026-12-15/all-small-positive-offsets/DEPENDENCIES.md), [theorems](2026-12-15/all-small-positive-offsets/THEOREMS.json), [local ledger](2026-12-15/all-small-positive-offsets/LEDGER.md), [replay](2026-12-15/all-small-positive-offsets/REPLAY.md), [hashes](2026-12-15/all-small-positive-offsets/SHA256SUMS). All 14 files read back at f0c0a77baf5e5943e369d3eea4e787d7fd9039a7. **Combined G9/G12/G14/G17: every integer 0<=d<=2floor(t^2/16), 128<=t<=a**, no gaps. Unrestricted H3 remains OPEN; no Lean/upstream acceptance. Parallel wider a>=3t results read but no exhaustive novelty audit.

- 2026-12-15, [c=L boundary, widened rank-free band, and peeled negative transfers](2026-12-15/diagonal-threshold-and-larger-defect-free-band/LEDGER.md). The entire strict boundary c=a+b−2 is covered; the high-third-axis band no longer needs E−L≥3. This leaves the general case open. [Dependencies](2026-12-15/diagonal-threshold-and-larger-defect-free-band/DEPENDENCIES.md), [replay](2026-12-15/diagonal-threshold-and-larger-defect-free-band/REPLAY.md).

- 2026-12-15, [G18: aggregate residual packing, all small offsets at t>=22](https://github.com/miracleyacchi-lab/open-math-research/blob/3d5d8335f7c0abd6c47c82631e1b706fa9621bb8/Friedland/Workstreams/RECT-H3/2026-12-15/aggregate-small-offset-packing/PROOF.md), proof blob 4fe51127073f1ced87aa46f81e8182856a938c0f. Strict H3, 22<=t<=a, 1<=d<=t-1, together with G9 all d=0..t-1, lowering G17's 128 cutoff. The intermediate uses at most one unit star; aggregate smaller weights ensure descending packing with exact waste bin. [Dependencies](2026-12-15/aggregate-small-offset-packing/DEPENDENCIES.md), [theorem](2026-12-15/aggregate-small-offset-packing/THEOREMS.json), [ledger](2026-12-15/aggregate-small-offset-packing/LEDGER.md), [replay](2026-12-15/aggregate-small-offset-packing/REPLAY.md), [hashes](2026-12-15/aggregate-small-offset-packing/SHA256SUMS). All nine files read back equal at 3d5d8335f7c0abd6c47c82631e1b706fa9621bb8, 7413 arithmetic and 93 complete allocations. No new tensor rank computation or Lean; general H3 remains open. Positive residual workstream retained here; independent Gale and negative transfers assigned in user-facing handoff instructions.

- 2026-12-15, [G19–G20: low-t quadratic positive band](https://github.com/miracleyacchi-lab/open-math-research/blob/9d1f45fa05cc4019315a53e30e02367ab5b8d2e2/Friedland/Workstreams/RECT-H3/2026-12-15/low-t-quadratic-positive-band/PROOF.md) proof blob 8a7753996db72d86251cb497247f4c5adeeabaed. G19 small residuals for 14<=t<=a, 1<=d<=t-1. G20 odd t<=d<=2floor(t^2/16) for t>=14; §5 extends even G12 to t=14,15. With G9/G12, ALL integer 0<=d<=2floor(t^2/16), t>=14. Improves old full-band cutoff 128→14 and G18 small-offset cutoff 22→14. [Dependencies](2026-12-15/low-t-quadratic-positive-band/DEPENDENCIES.md), [theorems](2026-12-15/low-t-quadratic-positive-band/THEOREMS.json), [local ledger](2026-12-15/low-t-quadratic-positive-band/LEDGER.md), [replay](2026-12-15/low-t-quadratic-positive-band/REPLAY.md), [hashes](2026-12-15/low-t-quadratic-positive-band/SHA256SUMS). All 11 files read back equal at 9d1f45fa05cc4019315a53e30e02367ab5b8d2e2; 23,945 arithmetic sample calls and 234 complete allocation replays. No new original full tensor rank or Lean verification. General H3 still OPEN. Positive-band and independent Gale/negative workstreams remain distinct.

- 2026-12-15, [contact planes, finite bounded reduction, and global negative peeling](2026-12-15/contact-planes-and-global-negative-peeling/LEDGER.md). Rank-unrestricted linear bands and pure-axis expansion; bounded obstructions reduced to a finite box, with k≤7 closed. Negative-budget parity-free, enlarged-gate, and genuine cluster constructions. Unrestricted H3 remains open. [Dependencies](2026-12-15/contact-planes-and-global-negative-peeling/DEPENDENCIES.md), [replay](2026-12-15/contact-planes-and-global-negative-peeling/REPLAY.md).

- 2026-12-15, [G21–G23: larger positive offsets and linear terminal gap](https://github.com/miracleyacchi-lab/open-math-research/blob/50d1a60eb2bf178426f6d19233b3beb6de9ba7e1/Friedland/Workstreams/RECT-H3/2026-12-15/large-positive-offset-bands/PROOF.md) proof blob 15cba8e0357ccf4842dd9602c9be6d6653efd671. t>=14, ALL d=0..floor(t²/2)-2 (G22, extends G21). t>=21, d<=min(t(t-7),floor(t²/4)+(floor(t/2)+1)(L-4t)-2) (G23); canonical adjacent positive budgets now all except at most final 6t residuals. Extended small-source gate, high-weight interval reservation, at most 3 preloads with u>=3, shared donor pools and aggregate exact packing. [Dependencies](2026-12-15/large-positive-offset-bands/DEPENDENCIES.md) [theorems](2026-12-15/large-positive-offset-bands/THEOREMS.json) [ledger](2026-12-15/large-positive-offset-bands/LEDGER.md) [replay](2026-12-15/large-positive-offset-bands/REPLAY.md) [hashes](2026-12-15/large-positive-offset-bands/SHA256SUMS). All 12 files read back equal at 50d1a60eb2bf178426f6d19233b3beb6de9ba7e1; 6936 arithmetic sample calls, 70 complete allocation replays, 15200 exact bounded coefficient triples. No new original tensor rank/Lean verification. General H3 remains OPEN; independent Gale/negative transfer workstreams remain separate.

- 2026-12-15, [bounded Gale branch closed; wider contact and negative bands](2026-12-15/bounded-gale-closure-and-extended-negative-routing/LEDGER.md). Exact filter, verified star constructions and 80 final genuine derivative-rank certificates. This eliminates the bounded branch, not general noncontainment. The adjoining all-rank and negative-budget theorems are stated in their own domains. [Dependencies](2026-12-15/bounded-gale-closure-and-extended-negative-routing/DEPENDENCIES.md), [replay](2026-12-15/bounded-gale-closure-and-extended-negative-routing/REPLAY.md).


- 2026-12-15, [G24–G27: complete positive canonical layer for t>=21](https://github.com/miracleyacchi-lab/open-math-research/blob/66876e7d432d3ff10bd30f8a9840ccbcfd87809c/Friedland/Workstreams/RECT-H3/2026-12-15/terminal-positive-canonical/PROOF.md), proof blob 772f95000a49e5e37c4a839627d7f33ba999918f. G24: g>=4t. G25: overlap-normalized small source on short suffixes and two-disjoint-column ordinary full source. G26: all u>=1 tail (g=3,4 excluded by a<3t arithmetic, otherwise prior WIDE). G27: u=0, exceptional donor P, send entire intermediate stars to Q, isolate P's coordinate columns, pair regular donors to exchange stars 3/4 for g=3,4. Combined with fixed G9/G12/G23 and parallel WIDE yields every 21<=t<=a, f(t)<=E<f(t+1), E<=tL; all ownership remainder, parity and slack conditions removed within domain. [Dependencies](https://github.com/miracleyacchi-lab/open-math-research/blob/66876e7d432d3ff10bd30f8a9840ccbcfd87809c/Friedland/Workstreams/RECT-H3/2026-12-15/terminal-positive-canonical/DEPENDENCIES.md), [theorems](https://github.com/miracleyacchi-lab/open-math-research/blob/66876e7d432d3ff10bd30f8a9840ccbcfd87809c/Friedland/Workstreams/RECT-H3/2026-12-15/terminal-positive-canonical/THEOREMS.json), [ledger](https://github.com/miracleyacchi-lab/open-math-research/blob/66876e7d432d3ff10bd30f8a9840ccbcfd87809c/Friedland/Workstreams/RECT-H3/2026-12-15/terminal-positive-canonical/LEDGER.md), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/66876e7d432d3ff10bd30f8a9840ccbcfd87809c/Friedland/Workstreams/RECT-H3/2026-12-15/terminal-positive-canonical/REPLAY.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/66876e7d432d3ff10bd30f8a9840ccbcfd87809c/Friedland/Workstreams/RECT-H3/2026-12-15/terminal-positive-canonical/SHA256SUMS). At 66876e7d432d3ff10bd30f8a9840ccbcfd87809c all 14 files read back equal. 38,531 arithmetic calls, 66 entire allocation replays, six GF1009 local overlap and 16 coordinate checks, not distinct format counts. General H3 remains OPEN: positive t<21 outside earlier results and independent negative/Gale residue. No whole original rank, Lean, official acceptance or independent audit.

- 2026-12-15, [full third-axis ranges and mixed Hessian](2026-12-15/all-c-coverage-and-mixed-hessian/LEDGER.md). Full H3 for all eligible c in the stated growing-aspect regime; short third axis 2b≤5a and b≤3a for a≥27, without any rank or type assumption. 413 new exact projected-rank records; the large-aspect Hessian and transition proofs are analytic. The named negative-routing gates leave an explicit infinite perfect family, not a counterexample. [Replays](2026-12-15/all-c-coverage-and-mixed-hessian/REPLAY.md), [hashes](2026-12-15/all-c-coverage-and-mixed-hessian/SHA256SUMS). Unrestricted H3 remains open.

- 2026-12-15, [coefficient 50 and global negative packets](2026-12-15/linear-50-and-global-negative-packets/LEDGER.md): all Gale ranks at a≥1000 and ac≥50b², all eligible c at a≥6000(b/a)³, no additional minimum a at ac≥300b². Wider short-axis band and zero-demand negative cluster packet. A disjoint-cluster barrier is proved at perfect budget; the nonclustered path has an open rank step. [Replay](2026-12-15/linear-50-and-global-negative-packets/REPLAY.md), [hashes](2026-12-15/linear-50-and-global-negative-packets/SHA256SUMS). Unrestricted H3 and Lean remain open.


- 2026-12-15, [G28–G31: complete positive canonical layer for t>=6](https://github.com/miracleyacchi-lab/open-math-research/blob/116b9c3815171b47dbf113d1e56a8a088a9d7eb4/Friedland/Workstreams/RECT-H3/2026-12-15/low-positive-affine-classes/PROOF.md), proof blob 8ba5bbcee7fee15e4c648dfefca67c9ffcca6670. Exact arithmetic progression reduction for fixed (t,a,d,n), affine scalar gates and two-phase short/long allocation, direct clean higher-weight and heterogeneous J-type allocation, bounded residue via prior short-c (450) and nine exact star routes. Combined with G24–G27 and WIDE gives **every 6<=t<=a, f(t)<=E<f(t+1), E<=tL**. 491850 nonempty arithmetic classes, 42104 unbounded proved via affine endpoints/slope, 416 bounded residual classes; 2301 complete routing replays. [Dependencies](https://github.com/miracleyacchi-lab/open-math-research/blob/116b9c3815171b47dbf113d1e56a8a088a9d7eb4/Friedland/Workstreams/RECT-H3/2026-12-15/low-positive-affine-classes/DEPENDENCIES.md), [theorems](https://github.com/miracleyacchi-lab/open-math-research/blob/116b9c3815171b47dbf113d1e56a8a088a9d7eb4/Friedland/Workstreams/RECT-H3/2026-12-15/low-positive-affine-classes/THEOREMS.json), [ledger](https://github.com/miracleyacchi-lab/open-math-research/blob/116b9c3815171b47dbf113d1e56a8a088a9d7eb4/Friedland/Workstreams/RECT-H3/2026-12-15/low-positive-affine-classes/LEDGER.md), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/116b9c3815171b47dbf113d1e56a8a088a9d7eb4/Friedland/Workstreams/RECT-H3/2026-12-15/low-positive-affine-classes/REPLAY.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/116b9c3815171b47dbf113d1e56a8a088a9d7eb4/Friedland/Workstreams/RECT-H3/2026-12-15/low-positive-affine-classes/SHA256SUMS). All 15 files read back equal at 116b9c3815171b47dbf113d1e56a8a088a9d7eb4. No new original full tensor rank, Lean, upstream acceptance or independent audit. General H3 OPEN: positive t<6 outside earlier proofs, negative budgets and noncontainment Gale.

- 2026-12-15, [quadratic aspect and primitive negative path](2026-12-15/quadratic-aspect-and-primitive-negative-path/LEDGER.md): all eligible c in quadratic aspect bands, all c<L with b≤3a, and a four-row double-star theorem. The primitive-block reduction retains actual shared radial labels and handles a rounded last block; exact ranks on finite samples do not prove arbitrary primitive blocks. Fresh-axis and coordinate cut reductions recorded separately. [Replay](2026-12-15/quadratic-aspect-and-primitive-negative-path/REPLAY.md), [hashes](2026-12-15/quadratic-aspect-and-primitive-negative-path/SHA256SUMS). Overall H3 remains open.

- 2026-12-15, [G32–G34: multi-star bridges, bounded positive remainder and low negative peeling](https://github.com/miracleyacchi-lab/open-math-research/blob/534f80b4f72e49e1e3518b68ea6f3bbdfa7b2f8e/Friedland/Workstreams/RECT-H3/2026-12-15/low-budget-shared-graph-and-peeling/PROOF.md), proof blob e1a316c07dca1859e1bca65cff6e5319f0585877. G32 clean disjoint shared graph; G33 every positive canonical t=3..5 with L>=2404, t=3 a>=15 with L>=1000; combined prior all remaining positive formats bounded in L. 1035 exact progression classes (355 rays, 680 bounded); all ray tail margins and starts checked exactly. G34: negative s=2..5, a>=40, J-rho<=qW+2 or rho=0, all parity/gcd/slack, actual shared unit and global allocation. [Dependencies](https://github.com/miracleyacchi-lab/open-math-research/blob/534f80b4f72e49e1e3518b68ea6f3bbdfa7b2f8e/Friedland/Workstreams/RECT-H3/2026-12-15/low-budget-shared-graph-and-peeling/DEPENDENCIES.md), [local ledger](https://github.com/miracleyacchi-lab/open-math-research/blob/534f80b4f72e49e1e3518b68ea6f3bbdfa7b2f8e/Friedland/Workstreams/RECT-H3/2026-12-15/low-budget-shared-graph-and-peeling/LEDGER.md), [status](https://github.com/miracleyacchi-lab/open-math-research/blob/534f80b4f72e49e1e3518b68ea6f3bbdfa7b2f8e/Friedland/Workstreams/RECT-H3/2026-12-15/low-budget-shared-graph-and-peeling/THEOREMS.json), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/534f80b4f72e49e1e3518b68ea6f3bbdfa7b2f8e/Friedland/Workstreams/RECT-H3/2026-12-15/low-budget-shared-graph-and-peeling/REPLAY.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/534f80b4f72e49e1e3518b68ea6f3bbdfa7b2f8e/Friedland/Workstreams/RECT-H3/2026-12-15/low-budget-shared-graph-and-peeling/SHA256SUMS). Fixed 534f80b4f72e49e1e3518b68ea6f3bbdfa7b2f8e, all 16 files read back equal. Unrestricted H3 OPEN; finite positive residue not exhausted, negative outside gate, noncontainment Gale. No new full rank/Lean/independent review or upstream acceptance.

- 2026-12-15, [four-row interpolation, radial period extension and positive t=4,5](2026-12-15/four-row-interpolation-and-period-extension/LEDGER.md). All even critical ranks for four rows; odd sufficient slack gate; unbounded perfect negative families including the prior L=211n,Y=130n residual, with a generic pinning extension. Positive canonical t=4,5 now closed, including affine rays. [Replay](2026-12-15/four-row-interpolation-and-period-extension/REPLAY.md), [hashes](2026-12-15/four-row-interpolation-and-period-extension/SHA256SUMS). Unrestricted H3 and Lean remain open.

- 2026-12-15, [all canonical positive budgets](2026-12-15/all-canonical-positive-budgets/LEDGER.md): all strict formats with E≤tL for canonical t. The low positive t≤3 theorem completes the preceding t=4,5 and G31 layers; t=3 adds genuine normalized triangle and split bridges. [Proof](2026-12-15/all-canonical-positive-budgets/PROOF.md), [replay](2026-12-15/all-canonical-positive-budgets/REPLAY.md). Negative remaining budgets, Lean and the overall target remain open.

- 2026-12-15, [G35, clipped negative peeling and positive cross-check](https://github.com/miracleyacchi-lab/open-math-research/blob/393b498e8adf24d6c95ef4e86b83bbb5a743620e/Friedland/Workstreams/RECT-H3/2026-12-15/positive-crosscheck-and-clipped-negative-peeling/LEDGER.md): strict negative gates A/B in NEGATIVE.md with global short-template allocation, Hall, clipped overfill, and exterior rank estimates. For t=3 positive, separate upper tail and 7866 exact allocations + one literal GF(1009) full tangent rank 4347/4347; do not count as a new closure over the parallel all-positive theorem. [Negative proof](https://github.com/miracleyacchi-lab/open-math-research/blob/393b498e8adf24d6c95ef4e86b83bbb5a743620e/Friedland/Workstreams/RECT-H3/2026-12-15/positive-crosscheck-and-clipped-negative-peeling/NEGATIVE.md), [positive cross-check](https://github.com/miracleyacchi-lab/open-math-research/blob/393b498e8adf24d6c95ef4e86b83bbb5a743620e/Friedland/Workstreams/RECT-H3/2026-12-15/positive-crosscheck-and-clipped-negative-peeling/POSITIVE_CROSSCHECK.md), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/393b498e8adf24d6c95ef4e86b83bbb5a743620e/Friedland/Workstreams/RECT-H3/2026-12-15/positive-crosscheck-and-clipped-negative-peeling/REPLAY.md), [dependencies](https://github.com/miracleyacchi-lab/open-math-research/blob/393b498e8adf24d6c95ef4e86b83bbb5a743620e/Friedland/Workstreams/RECT-H3/2026-12-15/positive-crosscheck-and-clipped-negative-peeling/DEPENDENCIES.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/393b498e8adf24d6c95ef4e86b83bbb5a743620e/Friedland/Workstreams/RECT-H3/2026-12-15/positive-crosscheck-and-clipped-negative-peeling/SHA256SUMS). Fixed 393b498e8adf24d6c95ef4e86b83bbb5a743620e, all 17 files read back equal. Unrestricted H3, residual negative and noncontainment, Lean and official acceptance OPEN.

- 2026-12-15, [G36 sparse negative peeling and singleton transfers](https://github.com/miracleyacchi-lab/open-math-research/blob/c5cd87e0ff4caced0a7c1764dd578d3833e599b9/Friedland/Workstreams/RECT-H3/2026-12-15/sparse-negative-peeling-and-singleton/LEDGER.md): G35 arithmetic gates now with a>=4s+12 for s>=6 or a>=3s+2 for s>=12. Actual star-prefix fixed labels replace full-source rectangles; exact rectangle and exterior gates. Flexible short-template/waste/active-bin allocation, singleton s=1 private-donor theorem and perfect family (d+2,d(2n-1),d²n) for all d>=3,n>=2; another perfect family for all s>=12 at a=3s+2. Two literal full-rank GF1009 checks plus explicit arithmetic controls, not finite extrapolation. [Proof](https://github.com/miracleyacchi-lab/open-math-research/blob/c5cd87e0ff4caced0a7c1764dd578d3833e599b9/Friedland/Workstreams/RECT-H3/2026-12-15/sparse-negative-peeling-and-singleton/PROOF.md), [dependency DAG](https://github.com/miracleyacchi-lab/open-math-research/blob/c5cd87e0ff4caced0a7c1764dd578d3833e599b9/Friedland/Workstreams/RECT-H3/2026-12-15/sparse-negative-peeling-and-singleton/DEPENDENCIES.md), [theorems](https://github.com/miracleyacchi-lab/open-math-research/blob/c5cd87e0ff4caced0a7c1764dd578d3833e599b9/Friedland/Workstreams/RECT-H3/2026-12-15/sparse-negative-peeling-and-singleton/THEOREMS.json), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/c5cd87e0ff4caced0a7c1764dd578d3833e599b9/Friedland/Workstreams/RECT-H3/2026-12-15/sparse-negative-peeling-and-singleton/REPLAY.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/c5cd87e0ff4caced0a7c1764dd578d3833e599b9/Friedland/Workstreams/RECT-H3/2026-12-15/sparse-negative-peeling-and-singleton/SHA256SUMS). Fixed c5cd87e0ff4caced0a7c1764dd578d3833e599b9, all 11 files read back equal. Unrestricted negative and H3, Lean and official acceptance OPEN.

- 2026-12-15, [omitted-label Gale identities and displacement](2026-12-15/omitted-label-and-gale-displacement/LEDGER.md): moving-contact omitted corrections, compressed dimensions, Grassmann normals, mixed radical, fixed-first intersections and product-code tests. Separately all a=4 and even a=2s≥6 with s|R over every eligible c by actual tangent constructions. [Exact hypotheses](2026-12-15/omitted-label-and-gale-displacement/THEOREMS.json), [replay](2026-12-15/omitted-label-and-gale-displacement/REPLAY.md). Unrestricted noncontainment and H3 remain open.

- 2026-12-15, [G37 one added label at cyclic deficits 1 and 2](https://github.com/miracleyacchi-lab/open-math-research/blob/053045d44f0a160acf40f79340a64d096e8507a8/Friedland/Workstreams/RECT-H3/2026-12-15/one-added-label-cyclic-deficit/LEDGER.md): for strict a=2s>=6, c>L and 2bc-m(L+c) in {1,2}, R=sm+1 and H3. Imports only intermediate full/partial actual transfer rank, not equal-count critical conclusion; removes common-line obstruction by marked extraction and arbitrary j-subset Vandermonde. Infinite two-index negative family, 42,842 arithmetic regressions, 4 literal full ranks, 111 local marker subsets. [Proof](https://github.com/miracleyacchi-lab/open-math-research/blob/053045d44f0a160acf40f79340a64d096e8507a8/Friedland/Workstreams/RECT-H3/2026-12-15/one-added-label-cyclic-deficit/PROOF.md), [dependencies](https://github.com/miracleyacchi-lab/open-math-research/blob/053045d44f0a160acf40f79340a64d096e8507a8/Friedland/Workstreams/RECT-H3/2026-12-15/one-added-label-cyclic-deficit/DEPENDENCIES.md), [theorems](https://github.com/miracleyacchi-lab/open-math-research/blob/053045d44f0a160acf40f79340a64d096e8507a8/Friedland/Workstreams/RECT-H3/2026-12-15/one-added-label-cyclic-deficit/THEOREMS.json), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/053045d44f0a160acf40f79340a64d096e8507a8/Friedland/Workstreams/RECT-H3/2026-12-15/one-added-label-cyclic-deficit/REPLAY.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/053045d44f0a160acf40f79340a64d096e8507a8/Friedland/Workstreams/RECT-H3/2026-12-15/one-added-label-cyclic-deficit/SHA256SUMS). Fixed 053045d44f0a160acf40f79340a64d096e8507a8, all 13 files read back equal. Unrestricted nondivisible, negative, Gale and full H3, Lean/official acceptance OPEN.

- 2026-12-15, [local cuts and symmetric long-axis exclusion](2026-12-15/local-cuts-and-symmetric-long-axis/LEDGER.md): all ranks at coefficient 5/3 in the stated high-aspect regime, all c at a≥(5/2)X² for X≥100, and a separate small-deficit all-rank band. New local Grassmann and multicut criteria yield 13 exact arithmetic certificates; contact movement and line-exclusion constraints are recorded separately. [Replay](2026-12-15/local-cuts-and-symmetric-long-axis/REPLAY.md), [theorems](2026-12-15/local-cuts-and-symmetric-long-axis/THEOREMS.json). Unrestricted H3 remains open.

- 2026-12-15, [G38 unequal cyclic counts and middle even axis](https://github.com/miracleyacchi-lab/open-math-research/blob/296bc8c027a74820e1012fde2974a107e053c554/Friedland/Workstreams/RECT-H3/2026-12-15/mixed-count-cyclic-and-middle-axis/LEDGER.md): mixed m/m+1 groups, actual partial-rank bin proof with one fewer retained position, square pencil simple-spectrum argument at D=0; A arithmetic gate and unbounded negative family; B extends prior cyclic/G37 to even middle axis, odd-short-axis negative family; C exact clipped one-donor gate for any remainder and extra unbounded deficit family outside A/G37. 6,234 C arithmetic regressions (1,675 outside A), 693 actual local rows, 8 literal full ranks. [Proof](https://github.com/miracleyacchi-lab/open-math-research/blob/296bc8c027a74820e1012fde2974a107e053c554/Friedland/Workstreams/RECT-H3/2026-12-15/mixed-count-cyclic-and-middle-axis/PROOF.md), [dependencies](https://github.com/miracleyacchi-lab/open-math-research/blob/296bc8c027a74820e1012fde2974a107e053c554/Friedland/Workstreams/RECT-H3/2026-12-15/mixed-count-cyclic-and-middle-axis/DEPENDENCIES.md), [theorems](https://github.com/miracleyacchi-lab/open-math-research/blob/296bc8c027a74820e1012fde2974a107e053c554/Friedland/Workstreams/RECT-H3/2026-12-15/mixed-count-cyclic-and-middle-axis/THEOREMS.json), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/296bc8c027a74820e1012fde2974a107e053c554/Friedland/Workstreams/RECT-H3/2026-12-15/mixed-count-cyclic-and-middle-axis/REPLAY.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/296bc8c027a74820e1012fde2974a107e053c554/Friedland/Workstreams/RECT-H3/2026-12-15/mixed-count-cyclic-and-middle-axis/SHA256SUMS). Fixed 296bc8c027a74820e1012fde2974a107e053c554, all 13 files read back equal. Unrestricted negative/noncontainment/full H3 and Lean/official acceptance OPEN.

- 2026-12-15: [First-layer all-rank strips and cut lattices](2026-12-15/first-layer-half-square-and-cut-lattices/LEDGER.md). Actual tangent surjectivity and the integer grid in the effective, vanishing-ratio, and asymptotic half-square strips. Independent two-axis lattice and Plücker cut conditions; finite replay is abstract flags/arithmetic, not full tangent tests. [Theorems](2026-12-15/first-layer-half-square-and-cut-lattices/THEOREMS.json), [dependencies](2026-12-15/first-layer-half-square-and-cut-lattices/DEPENDENCIES.md), [replay](2026-12-15/first-layer-half-square-and-cut-lattices/REPLAY.md). Unrestricted H3 OPEN.

- 2026-12-15: [Whole first layer and aggregate frame shadow](2026-12-15/full-first-layer-and-aggregate-frame-shadow/LEDGER.md). For the effective and asymptotic aspect bands, every admitted c with E<2L has full true tangent rank and an integer witness, no lower bound on d/L. Additional unbounded-aspect low-d corridor and a structural no-increment theorem. [Dependency pins](2026-12-15/full-first-layer-and-aggregate-frame-shadow/DEPENDENCIES.md), [theorems](2026-12-15/full-first-layer-and-aggregate-frame-shadow/THEOREMS.json), [replay](2026-12-15/full-first-layer-and-aggregate-frame-shadow/REPLAY.md). Unrestricted H3 OPEN.

- 2026-12-15, [G39 multi-donor chunks and full windows](https://github.com/miracleyacchi-lab/open-math-research/blob/f3e440e359f695e08f073bc35de1f8faf30ff6a4/Friedland/Workstreams/RECT-H3/2026-12-15/multi-donor-chunks-and-full-windows/LEDGER.md): arbitrary full-edge sets, one partial receiver per sender but arbitrary many partial senders per target; genuine unequal full-normalized partial rank with exact marker accounting, discard dependent ordinary groups, disjoint third chunks plus one exact main donor. Uniform mixed full windows, unbounded w=s-3 canonical negative family beyond one-donor architecture, stars with arbitrarily many partial sources including odd short axis (5,2s,3s+2) and second infinite family. 20,166 checked window formats (14,506 outside designated G38C comparison), 61 pure multi-partial examples, 2,450 genuine normalized local checks with 31 retried nongeneric specializations, 8 literal full ranks. [Proof](https://github.com/miracleyacchi-lab/open-math-research/blob/f3e440e359f695e08f073bc35de1f8faf30ff6a4/Friedland/Workstreams/RECT-H3/2026-12-15/multi-donor-chunks-and-full-windows/PROOF.md), [dependencies](https://github.com/miracleyacchi-lab/open-math-research/blob/f3e440e359f695e08f073bc35de1f8faf30ff6a4/Friedland/Workstreams/RECT-H3/2026-12-15/multi-donor-chunks-and-full-windows/DEPENDENCIES.md), [theorems](https://github.com/miracleyacchi-lab/open-math-research/blob/f3e440e359f695e08f073bc35de1f8faf30ff6a4/Friedland/Workstreams/RECT-H3/2026-12-15/multi-donor-chunks-and-full-windows/THEOREMS.json), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/f3e440e359f695e08f073bc35de1f8faf30ff6a4/Friedland/Workstreams/RECT-H3/2026-12-15/multi-donor-chunks-and-full-windows/REPLAY.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/f3e440e359f695e08f073bc35de1f8faf30ff6a4/Friedland/Workstreams/RECT-H3/2026-12-15/multi-donor-chunks-and-full-windows/SHA256SUMS). Fixed f3e440e359f695e08f073bc35de1f8faf30ff6a4, all 19 files read back equal. Unrestricted H3 and Lean/official acceptance OPEN.

- 2026-12-15: [Asymptotic coefficient one and zero-cut movement](2026-12-15/high-aspect-coefficient-one-and-zero-cut/LEDGER.md). True tangent rank for a large-aspect higher-layer band and, asymptotically at a ≥ (1+δ)X², every eligible c. Independent effective higher-frame and nine-tenths first-layer strips. A stronger zero-cut residual movement bound is necessary only. [Dependencies](2026-12-15/high-aspect-coefficient-one-and-zero-cut/DEPENDENCIES.md), [theorems](2026-12-15/high-aspect-coefficient-one-and-zero-cut/THEOREMS.json), [replay](2026-12-15/high-aspect-coefficient-one-and-zero-cut/REPLAY.md). Unrestricted H3 OPEN.

- 2026-12-15: [Full-support plane compression and actual remainder periods](2026-12-15/full-support-plane-compression-and-actual-periods/LEDGER.md). Higher-layer all-support geometric proofs with linear Q, a shrinking margin without extra aspect/ratio gates, and a separate regime crossing coefficient one. Genuine overlapping-to-disjoint Gale periods for remainder one and arbitrary remainder under stated gates. [Theorems](2026-12-15/full-support-plane-compression-and-actual-periods/THEOREMS.json), [dependencies](2026-12-15/full-support-plane-compression-and-actual-periods/DEPENDENCIES.md), [replay](2026-12-15/full-support-plane-compression-and-actual-periods/REPLAY.md). Unrestricted H3 OPEN.

- 2026-12-15, [G40 generic pencil kernels and complete recovery of excluded ordinary groups](https://github.com/miracleyacchi-lab/open-math-research/blob/3dbfede30ea34ad95dc22e580a3f800b692d40c0/Friedland/Workstreams/RECT-H3/2026-12-15/recover-excluded-ordinary-pencil/LEDGER.md): for mixed two-plane G39 graph, **B>=5 allows every Z_g group to be recovered**, via all-W pencil-kernel incidence and conditional actual ownership. Exact N without Z penalty, other G39 gates retained; new negative family (8,2n,6n+19), n>=6, outside uniform windows in this split. 100,000 family, 1,996,980 full-edge arithmetic checks; 20,408 valid conditional pair samples, 32 genuine normalized target ranks, 2 actual full tangent ranks 5280,8576. [Proof](https://github.com/miracleyacchi-lab/open-math-research/blob/3dbfede30ea34ad95dc22e580a3f800b692d40c0/Friedland/Workstreams/RECT-H3/2026-12-15/recover-excluded-ordinary-pencil/PROOF.md), [dependencies](https://github.com/miracleyacchi-lab/open-math-research/blob/3dbfede30ea34ad95dc22e580a3f800b692d40c0/Friedland/Workstreams/RECT-H3/2026-12-15/recover-excluded-ordinary-pencil/DEPENDENCIES.md), [theorems](https://github.com/miracleyacchi-lab/open-math-research/blob/3dbfede30ea34ad95dc22e580a3f800b692d40c0/Friedland/Workstreams/RECT-H3/2026-12-15/recover-excluded-ordinary-pencil/THEOREMS.json), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/3dbfede30ea34ad95dc22e580a3f800b692d40c0/Friedland/Workstreams/RECT-H3/2026-12-15/recover-excluded-ordinary-pencil/REPLAY.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/3dbfede30ea34ad95dc22e580a3f800b692d40c0/Friedland/Workstreams/RECT-H3/2026-12-15/recover-excluded-ordinary-pencil/SHA256SUMS). Fixed 3dbfede30ea34ad95dc22e580a3f800b692d40c0, all 11 files read back equal. Full H3, graph feasibility, partial rounding/splitting, odd/odd, unrestricted Gale, Lean and official acceptance OPEN.

- 2026-12-15: [All normal dimensions through seven and superquadratic widths](2026-12-15/all-normal-layers-through-seven-and-superquadratic-width/LEDGER.md). All strict H3 formats with 0<=E-L<=7 proved, reducing only bounded leftovers to actual integer-factor GF(1009) certificates and same-r third-axis projection. Independent square-root-deficit and superquadratic-width theorems. [Theorems](2026-12-15/all-normal-layers-through-seven-and-superquadratic-width/THEOREMS.json), [dependencies](2026-12-15/all-normal-layers-through-seven-and-superquadratic-width/DEPENDENCIES.md), [replay](2026-12-15/all-normal-layers-through-seven-and-superquadratic-width/REPLAY.md). Unrestricted H3 OPEN.

- 2026-12-15: [Normal dimensions eight and nine, with coupled Cauchy modules](2026-12-15/normal-eight-nine-and-coupled-cauchy-modules/LEDGER.md). All d=8 and d=9 formats proved by paper gates and exact 120+111 actual-pair/Gale certificates; all d≥9 with a+b≥d²−2d+2 covered by an unbounded theorem. A separate coupled-module construction excludes the actual noncontained family at a=5,b=9n−3,d=2n. [Proofs](2026-12-15/normal-eight-nine-and-coupled-cauchy-modules/PROOF.md), [theorems](2026-12-15/normal-eight-nine-and-coupled-cauchy-modules/THEOREMS.json), [replay](2026-12-15/normal-eight-nine-and-coupled-cauchy-modules/REPLAY.md). Full H3 OPEN.

- 2026-12-15, [G41 subset ranks, fractional pools, split supported markers and automatic line exclusion](https://github.com/miracleyacchi-lab/open-math-research/blob/2e25994872ab77594d7ecccbfa2937e06242a853/Friedland/Workstreams/RECT-H3/2026-12-15/subset-pools-supported-markers-and-line/LEDGER.md): exact arbitrary selected-label partial rank and ordinary recycling; exact aggregate rank for independently rotatable fractional pools under (3), including several shared slots; actual multiple partial destinations by coordinate-support extraction under (6),(7); **automatic common-line exclusion from scalar budget for full-count main donors/pools** in G39/G40/G41A/B. Negative applications (11,18,79), (14,27,172); arbitrary K>=9 local pool family. 1,521 selected-label ranks, 5 rotated pools, 632 actual isolation checks, 27 recycling ranks, 917 vector spans, 3 literal full tangent ranks 630,3816,11376. [Proof](https://github.com/miracleyacchi-lab/open-math-research/blob/2e25994872ab77594d7ecccbfa2937e06242a853/Friedland/Workstreams/RECT-H3/2026-12-15/subset-pools-supported-markers-and-line/PROOF.md), [theorems](https://github.com/miracleyacchi-lab/open-math-research/blob/2e25994872ab77594d7ecccbfa2937e06242a853/Friedland/Workstreams/RECT-H3/2026-12-15/subset-pools-supported-markers-and-line/THEOREMS.json), [dependencies](https://github.com/miracleyacchi-lab/open-math-research/blob/2e25994872ab77594d7ecccbfa2937e06242a853/Friedland/Workstreams/RECT-H3/2026-12-15/subset-pools-supported-markers-and-line/DEPENDENCIES.md), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/2e25994872ab77594d7ecccbfa2937e06242a853/Friedland/Workstreams/RECT-H3/2026-12-15/subset-pools-supported-markers-and-line/REPLAY.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/2e25994872ab77594d7ecccbfa2937e06242a853/Friedland/Workstreams/RECT-H3/2026-12-15/subset-pools-supported-markers-and-line/SHA256SUMS). Fixed 2e25994872ab77594d7ecccbfa2937e06242a853, 28 files read back equal. All-format feasibility, arbitrary pooled rotation, uncontrolled receiver length, odd/odd, all noncontainment/negative, full H3, Lean and official acceptance OPEN.

- 2026-12-15: [Residue-module rank induction and Fourier high-normal family](2026-12-15/residue-module-induction-and-fourier-high-normal/LEDGER.md). Coupled modules for every reduced q/v with 2<=v<=18 and all partial row blocks under stated size gates, plus the separate all-height half-residue five-row result and an actual Fourier rank construction with d=b−1. [Proofs](2026-12-15/residue-module-induction-and-fourier-high-normal/PROOF.md), [dependencies](2026-12-15/residue-module-induction-and-fourier-high-normal/DEPENDENCIES.md), [replay](2026-12-15/residue-module-induction-and-fourier-high-normal/REPLAY.md). Unrestricted H3 OPEN.

- 2026-12-15: [Split Fourier bands and many high-normal strips](2026-12-15/fourier-split-bands-and-many-high-normal-strips/LEDGER.md). True full tangent rank for every c in the stated wide b-near-normal strip, at d=b−1 on an exact quadratic congruence ray, and for unbounded k in d=k(b−1)−η at larger width. [Proofs](2026-12-15/fourier-split-bands-and-many-high-normal-strips/PROOF.md), [theorems](2026-12-15/fourier-split-bands-and-many-high-normal-strips/THEOREMS.json), [replay](2026-12-15/fourier-split-bands-and-many-high-normal-strips/REPLAY.md). Unrestricted H3 OPEN.

- 2026-12-15, [G42 square-pencil pooling and coupled markers](https://github.com/miracleyacchi-lab/open-math-research/blob/f240a7bd51a999c121487122971063f1aadcc0d2/Friedland/Workstreams/RECT-H3/2026-12-15/square-pencil-pools-and-coupled-markers/LEDGER.md): arbitrary selected-label exact pooling in the low square pencil m=B, K=B via simultaneous nonzero coordinate minors and diagonal torus degeneration, removing B>=2K. Arbitrary mixed-square star theorem; all B>=5, all s>=2(B-1)^2 in the stated congruence progression, canonical negative t=floor((B-2)/2), unbounded; (6,10n,14n+3) all n>=2. Actual supported marker coverage unions, label-capacity Hall or pair-factorization, earlier-target marked evaluations by triangular actual elimination, automatic global-marker line gate. All (5,2s,3s+1), s>=3 including odd s by one coupled six-row minor and fixed exact local 5x5 certificate (overlap with parallel Fourier at large b). 96 square-pool ranks, 2134 coordinate minors, 60,300 family arithmetic, 765 isolation identities, 60 local small-pencil certificates, 200,000 line tests, 20 exact fixed-block triple ranks, 6 odd coupled assemblies, 13 literal full tangent ranks. [Proof](https://github.com/miracleyacchi-lab/open-math-research/blob/f240a7bd51a999c121487122971063f1aadcc0d2/Friedland/Workstreams/RECT-H3/2026-12-15/square-pencil-pools-and-coupled-markers/PROOF.md), [theorems](https://github.com/miracleyacchi-lab/open-math-research/blob/f240a7bd51a999c121487122971063f1aadcc0d2/Friedland/Workstreams/RECT-H3/2026-12-15/square-pencil-pools-and-coupled-markers/THEOREMS.json), [dependencies](https://github.com/miracleyacchi-lab/open-math-research/blob/f240a7bd51a999c121487122971063f1aadcc0d2/Friedland/Workstreams/RECT-H3/2026-12-15/square-pencil-pools-and-coupled-markers/DEPENDENCIES.md), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/f240a7bd51a999c121487122971063f1aadcc0d2/Friedland/Workstreams/RECT-H3/2026-12-15/square-pencil-pools-and-coupled-markers/REPLAY.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/f240a7bd51a999c121487122971063f1aadcc0d2/Friedland/Workstreams/RECT-H3/2026-12-15/square-pencil-pools-and-coupled-markers/SHA256SUMS). Fixed f240a7bd51a999c121487122971063f1aadcc0d2, all 22 files read back equal. All-format feasibility, general rectangular pencil pooling and shared-source splitting for arbitrary B, odd/odd, unrestricted negative/noncontainment, full H3, Lean and official acceptance OPEN.

- 2026-12-15: [Exact Fourier incidence and quadratic rounding](2026-12-15/exact-fourier-incidence-and-quadratic-rounding/LEDGER.md). Exact local graph budget, signed high-normal strips down to quadratic width with the stated slack or divisibility conditions, and no congruence for any nonfinal admissible c at d=b−1,b≥a². A perfect quadratic-width family has k unbounded. [Proof](2026-12-15/exact-fourier-incidence-and-quadratic-rounding/PROOF.md), [theorems](2026-12-15/exact-fourier-incidence-and-quadratic-rounding/THEOREMS.json), [replay](2026-12-15/exact-fourier-incidence-and-quadratic-rounding/REPLAY.md). Unrestricted H3 OPEN.

- 2026-12-15: [Nonzero first chart and analytic adjacent Cauchy modules](2026-12-15/nonzero-first-chart-and-analytic-adjacent/LEDGER.md), [proof](2026-12-15/nonzero-first-chart-and-analytic-adjacent/PROOF.md), [precise statements](2026-12-15/nonzero-first-chart-and-analytic-adjacent/THEOREMS.json), [replay](2026-12-15/nonzero-first-chart-and-analytic-adjacent/REPLAY.md). Exact first-chart repair for upper-strip minimal residues and full actual tangent rank at the displayed widths; analytic denominator-unbounded q=1 modules; true whole-donor local ranks; one ambient omission branch excluded. Explicit infinite obstruction to disjoint Fourier partitioning, not to H3. Unrestricted noncontainment and H3 remain OPEN.

- 2026-12-15 [G43 diagonal rectangular pools and pair splitting](https://github.com/miracleyacchi-lab/open-math-research/blob/c37de87ab93c0167b9db3b132acad4be0f87fdeb/Friedland/Workstreams/RECT-H3/2026-12-15/rectangular-diagonal-pools-and-pair-splits/LEDGER.md): arbitrary selected rank on realizable diagonal common-kernel rectangular pencils; exact fractional pool under local shared-third-middle tags and fractional donor nonincidence, no large-middle rotation gate without full edges. Arbitrary mixed-count star gate and general negative-layer family unbounded k,p,s, t; symbolic local B-by-B coupled block for every B>=5, arbitrary disjoint low pairs under (5). 912 single-source ranks, 66 pools, 708 tested residual coordinate minors, 33,250 arithmetic, 150 local cyclic ranks, eight literal full tangent ranks. [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/c37de87ab93c0167b9db3b132acad4be0f87fdeb/Friedland/Workstreams/RECT-H3/2026-12-15/rectangular-diagonal-pools-and-pair-splits/PROOF.md) [THEOREMS.json](https://github.com/miracleyacchi-lab/open-math-research/blob/c37de87ab93c0167b9db3b132acad4be0f87fdeb/Friedland/Workstreams/RECT-H3/2026-12-15/rectangular-diagonal-pools-and-pair-splits/THEOREMS.json) [DEPENDENCIES.md](https://github.com/miracleyacchi-lab/open-math-research/blob/c37de87ab93c0167b9db3b132acad4be0f87fdeb/Friedland/Workstreams/RECT-H3/2026-12-15/rectangular-diagonal-pools-and-pair-splits/DEPENDENCIES.md) [REPLAY.md](https://github.com/miracleyacchi-lab/open-math-research/blob/c37de87ab93c0167b9db3b132acad4be0f87fdeb/Friedland/Workstreams/RECT-H3/2026-12-15/rectangular-diagonal-pools-and-pair-splits/REPLAY.md) [check.log](https://github.com/miracleyacchi-lab/open-math-research/blob/c37de87ab93c0167b9db3b132acad4be0f87fdeb/Friedland/Workstreams/RECT-H3/2026-12-15/rectangular-diagonal-pools-and-pair-splits/check.log) [pool3.log](https://github.com/miracleyacchi-lab/open-math-research/blob/c37de87ab93c0167b9db3b132acad4be0f87fdeb/Friedland/Workstreams/RECT-H3/2026-12-15/rectangular-diagonal-pools-and-pair-splits/pool3.log) [family.log](https://github.com/miracleyacchi-lab/open-math-research/blob/c37de87ab93c0167b9db3b132acad4be0f87fdeb/Friedland/Workstreams/RECT-H3/2026-12-15/rectangular-diagonal-pools-and-pair-splits/family.log) [global.log](https://github.com/miracleyacchi-lab/open-math-research/blob/c37de87ab93c0167b9db3b132acad4be0f87fdeb/Friedland/Workstreams/RECT-H3/2026-12-15/rectangular-diagonal-pools-and-pair-splits/global.log) [pair.log](https://github.com/miracleyacchi-lab/open-math-research/blob/c37de87ab93c0167b9db3b132acad4be0f87fdeb/Friedland/Workstreams/RECT-H3/2026-12-15/rectangular-diagonal-pools-and-pair-splits/pair.log) [SHA256SUMS](https://github.com/miracleyacchi-lab/open-math-research/blob/c37de87ab93c0167b9db3b132acad4be0f87fdeb/Friedland/Workstreams/RECT-H3/2026-12-15/rectangular-diagonal-pools-and-pair-splits/SHA256SUMS) [LEDGER.md](https://github.com/miracleyacchi-lab/open-math-research/blob/c37de87ab93c0167b9db3b132acad4be0f87fdeb/Friedland/Workstreams/RECT-H3/2026-12-15/rectangular-diagonal-pools-and-pair-splits/LEDGER.md). Fixed commit c37de87ab93c0167b9db3b132acad4be0f87fdeb; 18 files read back identical. Unrestricted H3, graph feasibility, uncontrolled shared full edges, multiway split, odd/odd, general negative/noncontainment, formal Lean and official acceptance OPEN.

- 2026-12-15: [Shared-source E=2b layer](2026-12-15/shared-source-two-b-layer/LEDGER.md), [complete layer proof](2026-12-15/shared-source-two-b-layer/PROOF.md), [genuine global indegree criterion](2026-12-15/shared-source-two-b-layer/UNIFORM_INDEGREE.md), [replay](2026-12-15/shared-source-two-b-layer/REPLAY.md). Strict H3 all E=2b, also adjacent E=2b−1 with 2c≤(a−2)L+1, and further Hall-gated shapes. Uses simultaneous actual first jet and full tangent conormal, not assumed independent donor rows. Unrestricted H3 OPEN.

- 2026-12-15: [All endpoint residues and odd offsets](2026-12-15/all-endpoint-residues-and-odd-offsets/LEDGER.md), [proofs](2026-12-15/all-endpoint-residues-and-odd-offsets/PROOF.md), [statements](2026-12-15/all-endpoint-residues-and-odd-offsets/THEOREMS.json), [replay](2026-12-15/all-endpoint-residues-and-odd-offsets/REPLAY.md). Full actual rank for d=b−1,b≥a²,a≥5 at every corresponding c, including the largest, by a complete lower-kernel to upper-cokernel Fourier transmission. Wide E=2b−1 except the stated residue, weighted transfers, groups of support three for odd offsets, and analytic Cauchy q=2 with unbounded denominators. Unrestricted H3 OPEN.

- 2026-12-15: [Multichannel, even offsets, and adjacent full layer](2026-12-15/multichannel-and-even-offsets/LEDGER.md), [proofs](2026-12-15/multichannel-and-even-offsets/PROOF.md), [theorems](2026-12-15/multichannel-and-even-offsets/THEOREMS.json), [replay](2026-12-15/multichannel-and-even-offsets/REPLAY.md). Actual H3 rank: subquadratic all-residue endpoint, all E=2b−1 at b≥a², growing even offsets, and all rounding within the stated signed strips. Unrestricted H3 OPEN.

- 2026-12-15: [Additive-width endpoint](2026-12-15/additive-width-endpoint/LEDGER.md), [proof](2026-12-15/additive-width-endpoint/PROOF.md), [replay](2026-12-15/additive-width-endpoint/REPLAY.md). For a≥65,b≥a+136,d=b−1, full actual critical tangent rank at every corresponding c without slack or congruence. Finite arithmetic is separate; unrestricted H3 OPEN.

- 2026-12-15 [G44 covariant full pencils and multiway Cauchy sharing](https://github.com/miracleyacchi-lab/open-math-research/blob/d30e88b9895cb33d752aca0be5fdcc9c06c47f41/Friedland/Workstreams/RECT-H3/2026-12-15/covariant-full-pencils-and-multiway-cauchy/LEDGER.md): exact pooled rank under improved shared cost J-1, and saturation J (automatic derivative-positive budget) with good-donor residual incidence (2); true variable K-by-d rank using one or many support markers and residual Cauchy blocks; arbitrary mixed-count multiway cluster stars via overlapping own third spans (4); separate independent kernel-tag channels (5) removing the disjoint-label and own-third-width bounds. Explicit aligned covariance obstruction to fractional donor also being a full receiver. 177 covariant pools, 2960 residual minors, 1655 coordinate and 102 genuine local ranks, 3 projected and 2 tagged all-target normalized checks, 32 tagged separation identities, literal full tangent rank 1200. [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/d30e88b9895cb33d752aca0be5fdcc9c06c47f41/Friedland/Workstreams/RECT-H3/2026-12-15/covariant-full-pencils-and-multiway-cauchy/PROOF.md) [THEOREMS.json](https://github.com/miracleyacchi-lab/open-math-research/blob/d30e88b9895cb33d752aca0be5fdcc9c06c47f41/Friedland/Workstreams/RECT-H3/2026-12-15/covariant-full-pencils-and-multiway-cauchy/THEOREMS.json) [DEPENDENCIES.md](https://github.com/miracleyacchi-lab/open-math-research/blob/d30e88b9895cb33d752aca0be5fdcc9c06c47f41/Friedland/Workstreams/RECT-H3/2026-12-15/covariant-full-pencils-and-multiway-cauchy/DEPENDENCIES.md) [REPLAY.md](https://github.com/miracleyacchi-lab/open-math-research/blob/d30e88b9895cb33d752aca0be5fdcc9c06c47f41/Friedland/Workstreams/RECT-H3/2026-12-15/covariant-full-pencils-and-multiway-cauchy/REPLAY.md) [covariant.log](https://github.com/miracleyacchi-lab/open-math-research/blob/d30e88b9895cb33d752aca0be5fdcc9c06c47f41/Friedland/Workstreams/RECT-H3/2026-12-15/covariant-full-pencils-and-multiway-cauchy/covariant.log) [local_split.log](https://github.com/miracleyacchi-lab/open-math-research/blob/d30e88b9895cb33d752aca0be5fdcc9c06c47f41/Friedland/Workstreams/RECT-H3/2026-12-15/covariant-full-pencils-and-multiway-cauchy/local_split.log) [gates.log](https://github.com/miracleyacchi-lab/open-math-research/blob/d30e88b9895cb33d752aca0be5fdcc9c06c47f41/Friedland/Workstreams/RECT-H3/2026-12-15/covariant-full-pencils-and-multiway-cauchy/gates.log) [global_verified.log](https://github.com/miracleyacchi-lab/open-math-research/blob/d30e88b9895cb33d752aca0be5fdcc9c06c47f41/Friedland/Workstreams/RECT-H3/2026-12-15/covariant-full-pencils-and-multiway-cauchy/global_verified.log) [tagged.log](https://github.com/miracleyacchi-lab/open-math-research/blob/d30e88b9895cb33d752aca0be5fdcc9c06c47f41/Friedland/Workstreams/RECT-H3/2026-12-15/covariant-full-pencils-and-multiway-cauchy/tagged.log) [tagged_check.log](https://github.com/miracleyacchi-lab/open-math-research/blob/d30e88b9895cb33d752aca0be5fdcc9c06c47f41/Friedland/Workstreams/RECT-H3/2026-12-15/covariant-full-pencils-and-multiway-cauchy/tagged_check.log) [SHA256SUMS](https://github.com/miracleyacchi-lab/open-math-research/blob/d30e88b9895cb33d752aca0be5fdcc9c06c47f41/Friedland/Workstreams/RECT-H3/2026-12-15/covariant-full-pencils-and-multiway-cauchy/SHA256SUMS) [LEDGER.md](https://github.com/miracleyacchi-lab/open-math-research/blob/d30e88b9895cb33d752aca0be5fdcc9c06c47f41/Friedland/Workstreams/RECT-H3/2026-12-15/covariant-full-pencils-and-multiway-cauchy/LEDGER.md). Fixed d30e88b9895cb33d752aca0be5fdcc9c06c47f41, all 20 files read back identical. Unrestricted graph feasibility, active small remainders, nonincidence removal, general negative/Gale, full H3, Lean and official acceptance OPEN.

- 2026-12-15: [Width-free central H3 band](2026-12-15/width-free-central-band/LEDGER.md), [proofs](2026-12-15/width-free-central-band/PROOF.md), [theorems](2026-12-15/width-free-central-band/THEOREMS.json), [replay](2026-12-15/width-free-central-band/REPLAY.md). All b,c at d=b−1,a≥65, and (after archived final three layers) every b−1−floor((7a−39)/9)≤d≤L at a≥1000. Commuting actual graph on d=kb includes the stated perfect family. Exact arithmetic/normalized calculations separated; unrestricted H3 OPEN.

- 2026-12-15: [Narrow adjacent and higher affine](2026-12-15/narrow-adjacent-and-higher-affine/LEDGER.md) and [proofs](2026-12-15/narrow-adjacent-and-higher-affine/PROOF.md). All strict E=2b−1 at a≥5,b≥3a−8 by actual mixed/shared evaluation components; smaller widths under stated residual gates. Higher signed strips with b≥100a² max(1,k/g), genuine noncolliding-node ordinary-channel proof. Unrestricted H3 OPEN.


- 2026-12-15 G45: [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/acf7d34b75dc951526d17893404aac74b73de87d/Friedland/Workstreams/RECT-H3/2026-12-15/two-type-matching-and-local-marker-graphs/PROOF.md) [THEOREMS.json](https://github.com/miracleyacchi-lab/open-math-research/blob/acf7d34b75dc951526d17893404aac74b73de87d/Friedland/Workstreams/RECT-H3/2026-12-15/two-type-matching-and-local-marker-graphs/THEOREMS.json) [DEPENDENCIES.md](https://github.com/miracleyacchi-lab/open-math-research/blob/acf7d34b75dc951526d17893404aac74b73de87d/Friedland/Workstreams/RECT-H3/2026-12-15/two-type-matching-and-local-marker-graphs/DEPENDENCIES.md) [REPLAY.md](https://github.com/miracleyacchi-lab/open-math-research/blob/acf7d34b75dc951526d17893404aac74b73de87d/Friedland/Workstreams/RECT-H3/2026-12-15/two-type-matching-and-local-marker-graphs/REPLAY.md) [LEDGER.md](https://github.com/miracleyacchi-lab/open-math-research/blob/acf7d34b75dc951526d17893404aac74b73de87d/Friedland/Workstreams/RECT-H3/2026-12-15/two-type-matching-and-local-marker-graphs/LEDGER.md) [check.log](https://github.com/miracleyacchi-lab/open-math-research/blob/acf7d34b75dc951526d17893404aac74b73de87d/Friedland/Workstreams/RECT-H3/2026-12-15/two-type-matching-and-local-marker-graphs/check.log) [SHA256SUMS](https://github.com/miracleyacchi-lab/open-math-research/blob/acf7d34b75dc951526d17893404aac74b73de87d/Friedland/Workstreams/RECT-H3/2026-12-15/two-type-matching-and-local-marker-graphs/SHA256SUMS). Exact two-inventory dedicated no-full matching; independent marker local graph with arbitrary full-edge sets and multiple tagged sources, optional dedicated complement, no whole-source local or full third-span requirement. Two analytic unbounded families G45D.1 and G45D.2. Normalized all-target and literal exact finite regressions separate. Fixed acf7d34b75dc951526d17893404aac74b73de87d, all 19 files read back identical. Unrestricted graph feasibility, general fractional full-source nonincidence, odd/odd, Gale, full H3, Lean/referee/official acceptance OPEN.

- 2026-12-15: [Upper screen and quadruple adjacency](2026-12-15/upper-screen-and-quadruple-adjacency/LEDGER.md), [proofs](2026-12-15/upper-screen-and-quadruple-adjacency/PROOF.md), [replay](2026-12-15/upper-screen-and-quadruple-adjacency/REPLAY.md). All b≤d≤L−3 for a≥26, via actual shared receiver and exact arithmetic layout certificates; 271 remaining candidates for these upper α≥4 routes, a,b≤25. All E=2b−1 for a≥5,b≥2a by genuine quadruple transfers. Unrestricted H3 OPEN.


- 2026-12-15 G46: [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/1e9435172f564f96ba040e75dfa24787666bfd36/Friedland/Workstreams/RECT-H3/2026-12-15/antipodal-marker-slots-and-unbounded-high-count/PROOF.md) [THEOREMS.json](https://github.com/miracleyacchi-lab/open-math-research/blob/1e9435172f564f96ba040e75dfa24787666bfd36/Friedland/Workstreams/RECT-H3/2026-12-15/antipodal-marker-slots-and-unbounded-high-count/THEOREMS.json) [DEPENDENCIES.md](https://github.com/miracleyacchi-lab/open-math-research/blob/1e9435172f564f96ba040e75dfa24787666bfd36/Friedland/Workstreams/RECT-H3/2026-12-15/antipodal-marker-slots-and-unbounded-high-count/DEPENDENCIES.md) [REPLAY.md](https://github.com/miracleyacchi-lab/open-math-research/blob/1e9435172f564f96ba040e75dfa24787666bfd36/Friedland/Workstreams/RECT-H3/2026-12-15/antipodal-marker-slots-and-unbounded-high-count/REPLAY.md) [LEDGER.md](https://github.com/miracleyacchi-lab/open-math-research/blob/1e9435172f564f96ba040e75dfa24787666bfd36/Friedland/Workstreams/RECT-H3/2026-12-15/antipodal-marker-slots-and-unbounded-high-count/LEDGER.md) [check.log](https://github.com/miracleyacchi-lab/open-math-research/blob/1e9435172f564f96ba040e75dfa24787666bfd36/Friedland/Workstreams/RECT-H3/2026-12-15/antipodal-marker-slots-and-unbounded-high-count/check.log) [check_e2.log](https://github.com/miracleyacchi-lab/open-math-research/blob/1e9435172f564f96ba040e75dfa24787666bfd36/Friedland/Workstreams/RECT-H3/2026-12-15/antipodal-marker-slots-and-unbounded-high-count/check_e2.log) [SHA256SUMS](https://github.com/miracleyacchi-lab/open-math-research/blob/1e9435172f564f96ba040e75dfa24787666bfd36/Friedland/Workstreams/RECT-H3/2026-12-15/antipodal-marker-slots-and-unbounded-high-count/SHA256SUMS). Antipodal sparse prescribed-degree pencil graphs, unequal/odd deficits and parity padding, actual e1/e2 marker extraction, source-specific exact Hall for singleton/pair/aggregate plus arithmetic sufficient bounds and complementary no-full dedicated rank. Rounded q=1 full window without congruence and arbitrary q>=2,K>=16q²,w>=K analytic full-window family in unbounded negative t=q-1. Separate finite rank/arithmetic checks. Fixed 1e9435172f564f96ba040e75dfa24787666bfd36, all 20 files read back identical. Unrestricted all-format graph existence, fractional full-main donor incidence, odd/odd, Gale, full H3, Lean/referee/official acceptance OPEN.

- 2026-12-15: [Whole uppermost layer and stationary two-arm directness](2026-12-15/whole-uppermost-and-two-arm-directness/LEDGER.md), [proofs](2026-12-15/whole-uppermost-and-two-arm-directness/PROOF.md), [replay](2026-12-15/whole-uppermost-and-two-arm-directness/REPLAY.md). All strict E=2L−3 (shared-bridge proof + exhaustive five finite original tangent cases). Both pure stationary branches excluded at E=2L+1; mixed branch open. Positive commuting offsets under explicit gates, and 249 remaining candidates for the selected upper α≥4 routes. Unrestricted H3 OPEN.

- 2026-12-15: [Complete center and first negative layer](2026-12-15/complete-center-and-first-negative/LEDGER.md), [proofs](2026-12-15/complete-center-and-first-negative/PROOF.md), [replay](2026-12-15/complete-center-and-first-negative/REPLAY.md). All strict d=b−1 by periodic gate proof and 73 exact finite pair/Gale certificates. All E=2L+1 at a≥16, any b,c, including perfect slack, by independently audited reverse incidence and integral Segre sections. Exact C separated; unrestricted H3 OPEN.


- 2026-12-15 G47: [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/5e20db086ae5606366fcfa2260bf50c6c8ef023f/Friedland/Workstreams/RECT-H3/2026-12-15/scalar-hall-ordered-recovery-and-odd-singleton/PROOF.md) [THEOREMS.json](https://github.com/miracleyacchi-lab/open-math-research/blob/5e20db086ae5606366fcfa2260bf50c6c8ef023f/Friedland/Workstreams/RECT-H3/2026-12-15/scalar-hall-ordered-recovery-and-odd-singleton/THEOREMS.json) [DEPENDENCIES.md](https://github.com/miracleyacchi-lab/open-math-research/blob/5e20db086ae5606366fcfa2260bf50c6c8ef023f/Friedland/Workstreams/RECT-H3/2026-12-15/scalar-hall-ordered-recovery-and-odd-singleton/DEPENDENCIES.md) [REPLAY.md](https://github.com/miracleyacchi-lab/open-math-research/blob/5e20db086ae5606366fcfa2260bf50c6c8ef023f/Friedland/Workstreams/RECT-H3/2026-12-15/scalar-hall-ordered-recovery-and-odd-singleton/REPLAY.md) [LEDGER.md](https://github.com/miracleyacchi-lab/open-math-research/blob/5e20db086ae5606366fcfa2260bf50c6c8ef023f/Friedland/Workstreams/RECT-H3/2026-12-15/scalar-hall-ordered-recovery-and-odd-singleton/LEDGER.md) [check.log](https://github.com/miracleyacchi-lab/open-math-research/blob/5e20db086ae5606366fcfa2260bf50c6c8ef023f/Friedland/Workstreams/RECT-H3/2026-12-15/scalar-hall-ordered-recovery-and-odd-singleton/check.log) [hall.log](https://github.com/miracleyacchi-lab/open-math-research/blob/5e20db086ae5606366fcfa2260bf50c6c8ef023f/Friedland/Workstreams/RECT-H3/2026-12-15/scalar-hall-ordered-recovery-and-odd-singleton/hall.log) [ordered.log](https://github.com/miracleyacchi-lab/open-math-research/blob/5e20db086ae5606366fcfa2260bf50c6c8ef023f/Friedland/Workstreams/RECT-H3/2026-12-15/scalar-hall-ordered-recovery-and-odd-singleton/ordered.log) [family.log](https://github.com/miracleyacchi-lab/open-math-research/blob/5e20db086ae5606366fcfa2260bf50c6c8ef023f/Friedland/Workstreams/RECT-H3/2026-12-15/scalar-hall-ordered-recovery-and-odd-singleton/family.log) [odd.log](https://github.com/miracleyacchi-lab/open-math-research/blob/5e20db086ae5606366fcfa2260bf50c6c8ef023f/Friedland/Workstreams/RECT-H3/2026-12-15/scalar-hall-ordered-recovery-and-odd-singleton/odd.log) [odd_family.log](https://github.com/miracleyacchi-lab/open-math-research/blob/5e20db086ae5606366fcfa2260bf50c6c8ef023f/Friedland/Workstreams/RECT-H3/2026-12-15/scalar-hall-ordered-recovery-and-odd-singleton/odd_family.log) [SHA256SUMS](https://github.com/miracleyacchi-lab/open-math-research/blob/5e20db086ae5606366fcfa2260bf50c6c8ef023f/Friedland/Workstreams/RECT-H3/2026-12-15/scalar-hall-ordered-recovery-and-odd-singleton/SHA256SUMS). Exact marker-layout Hall and scalar capacity with >=2 unmarked coordinates; common pencil B>=2K−1 (or actual pair support rank), ordered recovery of marked evaluations with genuine earlier-target corrections and monotone greedy closure. General balanced windows for q,b,K,w,v as in G47C, all negative layer indices t by explicit infinite subfamilies, not all formats. Odd-axis singleton full normalization and scalar gate, explicit infinite family for every B>=5,s>=B (odd/odd for odd B). Seven actual normalized examples, five original tangent certificates; finite exact checks separate. Fixed 5e20db086ae5606366fcfa2260bf50c6c8ef023f, all 19 artifacts read back identical. Concurrent complete-center-and-first-negative preserved. Arbitrary full-main fractional incidence, universal graph existence, general odd/odd and Gale, unrestricted H3, Lean/referee/official acceptance OPEN.

- 2026-12-15: [Whole first negative layer](2026-12-15/whole-first-negative-layer/LEDGER.md), [proof](2026-12-15/whole-first-negative-layer/PROOF.md), [replay](2026-12-15/whole-first-negative-layer/REPLAY.md). Every strict admissible E=2L+1, via internal-bin reverse incidence and eight exhaustive independently replayed original GF(1009) tangent matrices. Unrestricted H3 OPEN.


## Complete second negative layer (`E=2L+2`)

- **M+C:** [Complete proof and replay](2026-12-15/whole-second-negative-layer/PROOF.md). Ordinary Y2 block reverse incidence and odd-overflow shared derivatives apply to the original tangent system. The proof gives the exact finite complement, all 17 covered by two independent finite-field methods. The full rank then implies the prescribed integer-grid conclusion in this layer.
- **M/O:** [Gated higher multiplicity](2026-12-15/whole-second-negative-layer/HIGHER_MULTIPLICITY.md) applies under stated geometric and packing conditions; neither unrestricted higher multiplicity nor official H3 is claimed.


- 2026-12-15 G48: [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/4f3b0ea09c67f3bd24cfce3d4a24137d4189c932/Friedland/Workstreams/RECT-H3/2026-12-15/diagonal-repeated-markers-and-all-singleton-jets/PROOF.md) [THEOREMS.json](https://github.com/miracleyacchi-lab/open-math-research/blob/4f3b0ea09c67f3bd24cfce3d4a24137d4189c932/Friedland/Workstreams/RECT-H3/2026-12-15/diagonal-repeated-markers-and-all-singleton-jets/THEOREMS.json) [DEPENDENCIES.md](https://github.com/miracleyacchi-lab/open-math-research/blob/4f3b0ea09c67f3bd24cfce3d4a24137d4189c932/Friedland/Workstreams/RECT-H3/2026-12-15/diagonal-repeated-markers-and-all-singleton-jets/DEPENDENCIES.md) [REPLAY.md](https://github.com/miracleyacchi-lab/open-math-research/blob/4f3b0ea09c67f3bd24cfce3d4a24137d4189c932/Friedland/Workstreams/RECT-H3/2026-12-15/diagonal-repeated-markers-and-all-singleton-jets/REPLAY.md) [LEDGER.md](https://github.com/miracleyacchi-lab/open-math-research/blob/4f3b0ea09c67f3bd24cfce3d4a24137d4189c932/Friedland/Workstreams/RECT-H3/2026-12-15/diagonal-repeated-markers-and-all-singleton-jets/LEDGER.md) [check.log](https://github.com/miracleyacchi-lab/open-math-research/blob/4f3b0ea09c67f3bd24cfce3d4a24137d4189c932/Friedland/Workstreams/RECT-H3/2026-12-15/diagonal-repeated-markers-and-all-singleton-jets/check.log) [packed.log](https://github.com/miracleyacchi-lab/open-math-research/blob/4f3b0ea09c67f3bd24cfce3d4a24137d4189c932/Friedland/Workstreams/RECT-H3/2026-12-15/diagonal-repeated-markers-and-all-singleton-jets/packed.log) [allline.log](https://github.com/miracleyacchi-lab/open-math-research/blob/4f3b0ea09c67f3bd24cfce3d4a24137d4189c932/Friedland/Workstreams/RECT-H3/2026-12-15/diagonal-repeated-markers-and-all-singleton-jets/allline.log) [ordered.log](https://github.com/miracleyacchi-lab/open-math-research/blob/4f3b0ea09c67f3bd24cfce3d4a24137d4189c932/Friedland/Workstreams/RECT-H3/2026-12-15/diagonal-repeated-markers-and-all-singleton-jets/ordered.log) [family.log](https://github.com/miracleyacchi-lab/open-math-research/blob/4f3b0ea09c67f3bd24cfce3d4a24137d4189c932/Friedland/Workstreams/RECT-H3/2026-12-15/diagonal-repeated-markers-and-all-singleton-jets/family.log) [SHA256SUMS](https://github.com/miracleyacchi-lab/open-math-research/blob/4f3b0ea09c67f3bd24cfce3d4a24137d4189c932/Friedland/Workstreams/RECT-H3/2026-12-15/diagonal-repeated-markers-and-all-singleton-jets/SHA256SUMS). Remove B>=2K−1 via actual diagonal pair degeneration B>=K; repeated marker coordinates p>K with exact scalar Hall and two globally unreserved axes, arbitrary pair ownership under normalization budgets. All singleton source true B/C-arm differences yield M_h−1 rows per evaluation, full cost K_f−1; one never-reserved axis scalar Hall and ordered extraction. All-label singleton main donor exact rank when ell>=M, lower bound otherwise and ordinary completion under cyclic incidence. All uniform R=A m formats with ell>=m or d=0 (plus trivial branches); explicit small-B and all-line analytic families. Seven actual normalized and original tangent tests, finite checks separate. Fixed 4f3b0ea09c67f3bd24cfce3d4a24137d4189c932, all 17 files read back identical. Parallel first and second negative layers preserved. Universal graph feasibility, uniform ell<m,d>0 gap, fractionally shared pair donors, general Gale, full H3/Lean/official acceptance OPEN.


### 2026-12-15 JST — RECT-H3 G49: singleton polynomial bins and divisible-rank closure
- **P (G49A):** Singleton source independent columns allow monic divided-difference extraction at the INCLUDED last exponent of a block (no omitted marker position). Exact rank min(M min(d+1,K),K ell) if bin width sum<=M (in particular M>=K+d); both saturated and deficient row budgets.
- **P (G49B):** Entire strict uniform R=A m branch (and B divides R via swapping) now proved, arbitrary parity, all ell and d; closes former G48E explicit ell<m,d>0 gap. Unbounded regression family A>=5,K>=A²,B=2K+1,C=L+2,R=A(K+1); prior constant-subspace gate fails. Not a claim that this family is absent from all other methods.
- **P (G49C/D):** Single-donor F_h subset S_g inclusion removed when constrained extra ordinary restriction is surjective (mixed-count dimensional gate automatic). Fractional singleton pooled rank min(sum_h M_h min(d_h+1,K),K ell) under nonincidence and common-functional stack/local rank gates. Shared full maps allowed; stack B>=K+f_h+1 automatic for mixed counts d_h>=1. General graph and pair pooling remain unresolved.
- **C:** 737 exact bin checks (572 fractional cuts, 70 tight exponent budgets), 30,047 uniform arithmetic cases (2,893 old gap category); sampled 32,626 nonuniform, 2,188 passing cyclic, 1,283 bin targets. Six original tangent matrices modulo 1009 full ranks 1800,1870,385,420,630,4752; 6 shared-map pools, 20 fractional donors. Finite tests distinct from universal proofs.
- **O:** General nonuniform graph feasibility when neither axis divides R, general donor/receiver overlap, pair fractional, general Gale, full H3, Lean, independent review and official acceptance. Initial/presave both common ledgers read, earlier concurrent E=2L+1,+2 and Hessian work preserved. Fixed proof commit aa80dbc43df4efeb4d4be1bcd5e2cd160c6a322f, all 15 files read back identical: [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/aa80dbc43df4efeb4d4be1bcd5e2cd160c6a322f/Friedland/Workstreams/RECT-H3/2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md) [DEPENDENCIES.md](https://github.com/miracleyacchi-lab/open-math-research/blob/aa80dbc43df4efeb4d4be1bcd5e2cd160c6a322f/Friedland/Workstreams/RECT-H3/2026-12-15/singleton-polynomial-bins-and-divisible-closure/DEPENDENCIES.md) [THEOREMS.json](https://github.com/miracleyacchi-lab/open-math-research/blob/aa80dbc43df4efeb4d4be1bcd5e2cd160c6a322f/Friedland/Workstreams/RECT-H3/2026-12-15/singleton-polynomial-bins-and-divisible-closure/THEOREMS.json) [REPLAY.md](https://github.com/miracleyacchi-lab/open-math-research/blob/aa80dbc43df4efeb4d4be1bcd5e2cd160c6a322f/Friedland/Workstreams/RECT-H3/2026-12-15/singleton-polynomial-bins-and-divisible-closure/REPLAY.md) [LEDGER.md](https://github.com/miracleyacchi-lab/open-math-research/blob/aa80dbc43df4efeb4d4be1bcd5e2cd160c6a322f/Friedland/Workstreams/RECT-H3/2026-12-15/singleton-polynomial-bins-and-divisible-closure/LEDGER.md) [check.log](https://github.com/miracleyacchi-lab/open-math-research/blob/aa80dbc43df4efeb4d4be1bcd5e2cd160c6a322f/Friedland/Workstreams/RECT-H3/2026-12-15/singleton-polynomial-bins-and-divisible-closure/check.log) [bincheck.log](https://github.com/miracleyacchi-lab/open-math-research/blob/aa80dbc43df4efeb4d4be1bcd5e2cd160c6a322f/Friedland/Workstreams/RECT-H3/2026-12-15/singleton-polynomial-bins-and-divisible-closure/bincheck.log) [gate.log](https://github.com/miracleyacchi-lab/open-math-research/blob/aa80dbc43df4efeb4d4be1bcd5e2cd160c6a322f/Friedland/Workstreams/RECT-H3/2026-12-15/singleton-polynomial-bins-and-divisible-closure/gate.log) [poolcheck.log](https://github.com/miracleyacchi-lab/open-math-research/blob/aa80dbc43df4efeb4d4be1bcd5e2cd160c6a322f/Friedland/Workstreams/RECT-H3/2026-12-15/singleton-polynomial-bins-and-divisible-closure/poolcheck.log) [literal.json](https://github.com/miracleyacchi-lab/open-math-research/blob/aa80dbc43df4efeb4d4be1bcd5e2cd160c6a322f/Friedland/Workstreams/RECT-H3/2026-12-15/singleton-polynomial-bins-and-divisible-closure/literal.json) [SHA256SUMS](https://github.com/miracleyacchi-lab/open-math-research/blob/aa80dbc43df4efeb4d4be1bcd5e2cd160c6a322f/Friedland/Workstreams/RECT-H3/2026-12-15/singleton-polynomial-bins-and-divisible-closure/SHA256SUMS).


- 2026-12-15: [Whole third negative layer](2026-12-15/whole-third-negative-layer/PROOF.md), [ledger](2026-12-15/whole-third-negative-layer/LEDGER.md), [replay](2026-12-15/whole-third-negative-layer/REPLAY.md). M+C: every strict admissible E=2L+3, using shared literal derivative pencils in both overflow residues, exact span of an integral projected principal component for the short axis, and 27 exhausted literal GF(4) pair/Gale certificates. M: [unbounded multiplicity in residue one](2026-12-15/whole-third-negative-layer/ARBITRARY_Y_RESIDUE_ONE.md) under the stated geometric gates, plus gated arbitrary-Y ordinary allocation. O: unrestricted higher overflow, general non-contained Gale exclusion, H3, Lean and official acceptance.


- [All-remainder one-response transfer](2026-12-15/all-remainder-one-response-slack/PROOF.md): M under exact slack and geometry; 997 arithmetic stress checks C; multiple responses from the same low source O. Whole Y=3 closure unchanged.


- [Simultaneous multi-direction overflow](2026-12-15/simultaneous-multi-direction-overflow/PROOF.md), [replay](2026-12-15/simultaneous-multi-direction-overflow/REPLAY.md): M under stated gates, full shared transfer at every remainder and slack with batched literal radial anchors; comparator-coupled high pencils and whole two-row predecessor routing give separate domains. Entire prior maximal-remainder perfect stress ray is covered. C replays underlying true normalized derivative ranks; O unrestricted H3, full non-contained Gale exclusion and official acceptance.


### 2026-12-15 JST — RECT-H3 G50: fixed-quotient singleton overlap, subset salvage and alternating loss
- **P (G50A/B):** Exact subset rank min(p min(d+1,K),K ell) with all M exponents, p selected evaluations (bin width<=M). Fixed actual own and receiver quotients via isomorphism matching W to the fixed full-kernel flag; no stack surjectivity for local test. Common-functional components may overlap donors when h outside its own full component. In particular all one-full-receiver directed cycles allowed for these local tests (not arbitrary fractional pooling).
- **P (G50C/E):** Overlap-compatible private chunks, salvage unused ordinary labels, one main donor. Exact fractional pooling with acyclic donor/receiver overlap under unrestricted full-stack size B>=K+sum K_f; general cyclic fractional not yet proved.
- **P/O (G50F):** Under fixed quotients with M_h>K and minimum residual intersection dim(R_h intersect D_h)=max(0,r_h+dim D_h-K), stabilizer rotates residual through all generic r_h-planes. Equivalent augmented local rank test for cyclic fractions; its general transversality remains OPEN.
- **P (G50D):** Genuine local square singleton alternation: M=K, d=1, ell=2 and one full receiver, exact rank 2M for even M, 2M-1 for odd M. Odd loss cannot be removed by scalar gate alone; one extra ordinary row repairs it. Not global counterexample.
- **P:** Arbitrary unbounded nondivisible regression family A>=5,k>=4A²,B=2k+1,C=L+4,R=A(k+1)+ceil(A/2), neither axis divides R; both parity and arbitrary sizes. No all-archive novelty claim.
- **C:** 172 fixed subset exact, 17 square odd/even, 7 reciprocal pools (salvage), 5 acyclic fractional pools. 1200 dimension samples ->26 passing overlapping multi-donor layouts, 6 beyond tested G49 circular patterns both orientations; actual original tangent ranks 5104,2058,4290,4320,9984,2002 over F_1009 verified via exact block Schur elimination and normalized ranks. Finite evidence separate.
- **O:** Universal nonuniform graph feasibility, general cyclic fractional transversality, pair fractional pooling, general Gale, full H3, Lean, independent review and official acceptance. Preserved parallel third negative layer E=2L+3, all-remainder-one-response-slack and simultaneous multi-direction overflow. Both ledgers read start/presave. Fixed 7b7aa29e41d22e8f76096055b4b4c3ec44ad2403; all 18 bundle files read back identical: [PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/7b7aa29e41d22e8f76096055b4b4c3ec44ad2403/Friedland/Workstreams/RECT-H3/2026-12-15/fixed-quotient-singleton-overlap-and-alternating-obstruction/PROOF.md) [DEPENDENCIES.md](https://github.com/miracleyacchi-lab/open-math-research/blob/7b7aa29e41d22e8f76096055b4b4c3ec44ad2403/Friedland/Workstreams/RECT-H3/2026-12-15/fixed-quotient-singleton-overlap-and-alternating-obstruction/DEPENDENCIES.md) [THEOREMS.json](https://github.com/miracleyacchi-lab/open-math-research/blob/7b7aa29e41d22e8f76096055b4b4c3ec44ad2403/Friedland/Workstreams/RECT-H3/2026-12-15/fixed-quotient-singleton-overlap-and-alternating-obstruction/THEOREMS.json) [LEDGER.md](https://github.com/miracleyacchi-lab/open-math-research/blob/7b7aa29e41d22e8f76096055b4b4c3ec44ad2403/Friedland/Workstreams/RECT-H3/2026-12-15/fixed-quotient-singleton-overlap-and-alternating-obstruction/LEDGER.md) [REPLAY.md](https://github.com/miracleyacchi-lab/open-math-research/blob/7b7aa29e41d22e8f76096055b4b4c3ec44ad2403/Friedland/Workstreams/RECT-H3/2026-12-15/fixed-quotient-singleton-overlap-and-alternating-obstruction/REPLAY.md) [check.log](https://github.com/miracleyacchi-lab/open-math-research/blob/7b7aa29e41d22e8f76096055b4b4c3ec44ad2403/Friedland/Workstreams/RECT-H3/2026-12-15/fixed-quotient-singleton-overlap-and-alternating-obstruction/check.log) [search.log](https://github.com/miracleyacchi-lab/open-math-research/blob/7b7aa29e41d22e8f76096055b4b4c3ec44ad2403/Friedland/Workstreams/RECT-H3/2026-12-15/fixed-quotient-singleton-overlap-and-alternating-obstruction/search.log) [graphs.json](https://github.com/miracleyacchi-lab/open-math-research/blob/7b7aa29e41d22e8f76096055b4b4c3ec44ad2403/Friedland/Workstreams/RECT-H3/2026-12-15/fixed-quotient-singleton-overlap-and-alternating-obstruction/graphs.json) [normalized.log](https://github.com/miracleyacchi-lab/open-math-research/blob/7b7aa29e41d22e8f76096055b4b4c3ec44ad2403/Friedland/Workstreams/RECT-H3/2026-12-15/fixed-quotient-singleton-overlap-and-alternating-obstruction/normalized.log) [acyclic.log](https://github.com/miracleyacchi-lab/open-math-research/blob/7b7aa29e41d22e8f76096055b4b4c3ec44ad2403/Friedland/Workstreams/RECT-H3/2026-12-15/fixed-quotient-singleton-overlap-and-alternating-obstruction/acyclic.log) [fast_literal.log](https://github.com/miracleyacchi-lab/open-math-research/blob/7b7aa29e41d22e8f76096055b4b4c3ec44ad2403/Friedland/Workstreams/RECT-H3/2026-12-15/fixed-quotient-singleton-overlap-and-alternating-obstruction/fast_literal.log) [literal.json](https://github.com/miracleyacchi-lab/open-math-research/blob/7b7aa29e41d22e8f76096055b4b4c3ec44ad2403/Friedland/Workstreams/RECT-H3/2026-12-15/fixed-quotient-singleton-overlap-and-alternating-obstruction/literal.json) [SHA256SUMS](https://github.com/miracleyacchi-lab/open-math-research/blob/7b7aa29e41d22e8f76096055b4b4c3ec44ad2403/Friedland/Workstreams/RECT-H3/2026-12-15/fixed-quotient-singleton-overlap-and-alternating-obstruction/SHA256SUMS).


- [Whole fourth negative layer](2026-12-15/whole-fourth-negative-layer/PROOF.md), [replay](2026-12-15/whole-fourth-negative-layer/REPLAY.md): M+C, every strict E=2L+4. Covers intermediate remainder by true balanced pair packets and the two extremes by mobile Bertini down to a=7; checks 51 maximal-c complements exactly and projects with r fixed.
- [Unbounded leading negative bands](2026-12-15/arbitrary-leading-negative-bands/PROOF.md): M, E=nL+Y for unbounded n,Y under explicit axis and compatibility gates. True n-owner cross packets, (n+1)-owner source compatibilities, and simultaneous anchors handle all remainder/slack cases. C arithmetic only. O unrestricted H3, general non-contained Gale ranks, formal/official acceptance.


- [Projected wide leading bands](2026-12-15/projected-wide-leading-bands/PROOF.md): M, lowering the short-axis gate to a≥2n+2 in the stated wide domain with 2≤Y≤a+n−1. Literal n-owner / (n+1)-source extensions with an integral projected component of exact bilinear span. All corresponding c, and no extra parity or slack condition. C arithmetic only; O unrestricted H3.


- [Whole fifth negative layer](2026-12-15/whole-fifth-negative-layer/PROOF.md): M+C all strict E=2L+5, exact rectangular projected-moving span and 60 exhaustive maximal-c literal GF(1009) checks.
- [Whole sixth negative layer](2026-12-15/whole-sixth-negative-layer/PROOF.md): M+C all strict E=2L+6 and 119 exhaustive maximal-c GF(1009) checks. [Uniform packet width tail](2026-12-15/whole-sixth-negative-layer/UNIFORM_PACKET.md): M for all Y≥5 with a≥6 and L≥Y max(5,ceil(Y/2)+2), no extra slack/remainder restriction. Unrestricted H3, general non-contained Gale exclusion and official acceptance are O.


<!-- h3-g51-augmented-bins-at-infinity-20261215 -->
### 2026-12-15 JST — G51: G50F 交差次元の混合所有数全域への拡張、巡回端数プール
- **M+C (G51A/B/D)**: genuine fraction c=M(d+1)=Kλ+r, 0<r<K, ell=λ+1, M>K. Add d leading-coefficient evaluations (at infinity, diagnostics only) to the original polynomial bins. Augmented rank min(c+d,K ell) for **all M≥K+d−1**: cyclic column module with reduced leading degree, plus three overlap merges and exact finite complement. Together with original private/full ranks and G50B fixed quotient flags, dim(R∩D)=max(0,r+d−K). Every mixed-count fractional source m≥B/2 with a full receiver meets M≥K+d−1, so G50F is no additional condition there. Do not count diagnostic rows toward genuine H3.
- **M+C (G51E)**: original private/full ranks also established in narrow M=K+d−1 for K≥(d+1)^2 (all d), and all d≤8 (219 exact finite complement witnesses). Thus whole wide range M≥K+d and these narrow ranges have all three ranks.
- **M (G51C)**: fixed common-component quotient single-receiver cycles now pool all fractional capacities, not just integral floors, provided local rank/flag gates. Actual reciprocal (5,8,14), R=23, donor capacities 10+8 supply 18 and 9 ordinary rows complete 27; prior same-graph one-main gate misses one row. Not an archive-wide novelty claim.
- **C**: GF(1009) 874 baseline augmented, 24 additional overlap, 591 exhaustive small polynomial modules, 503 sampled modules + 37 baseline overlap, 3271 exploratory augmented, 219 finite complement, 54 private, six pooled and six literal original full-tangent checks. Counts overlap. See pinned [proof](https://github.com/miracleyacchi-lab/open-math-research/blob/b1e827c0f66e764b7a54ecc857757d858039a91c/Friedland/Workstreams/RECT-H3/2026-12-15/augmented-bins-at-infinity-and-cyclic-fractions/PROOF.md), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/b1e827c0f66e764b7a54ecc857757d858039a91c/Friedland/Workstreams/RECT-H3/2026-12-15/augmented-bins-at-infinity-and-cyclic-fractions/REPLAY.md), [theorems](https://github.com/miracleyacchi-lab/open-math-research/blob/b1e827c0f66e764b7a54ecc857757d858039a91c/Friedland/Workstreams/RECT-H3/2026-12-15/augmented-bins-at-infinity-and-cyclic-fractions/THEOREMS.json), [dependencies](https://github.com/miracleyacchi-lab/open-math-research/blob/b1e827c0f66e764b7a54ecc857757d858039a91c/Friedland/Workstreams/RECT-H3/2026-12-15/augmented-bins-at-infinity-and-cyclic-fractions/DEPENDENCIES.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/b1e827c0f66e764b7a54ecc857757d858039a91c/Friedland/Workstreams/RECT-H3/2026-12-15/augmented-bins-at-infinity-and-cyclic-fractions/SHA256SUMS), [finite complement](https://github.com/miracleyacchi-lab/open-math-research/blob/b1e827c0f66e764b7a54ecc857757d858039a91c/Friedland/Workstreams/RECT-H3/2026-12-15/augmented-bins-at-infinity-and-cyclic-fractions/narrow.log), [literal witnesses](https://github.com/miracleyacchi-lab/open-math-research/blob/b1e827c0f66e764b7a54ecc857757d858039a91c/Friedland/Workstreams/RECT-H3/2026-12-15/augmented-bins-at-infinity-and-cyclic-fractions/literal.json), [literal ranks](https://github.com/miracleyacchi-lab/open-math-research/blob/b1e827c0f66e764b7a54ecc857757d858039a91c/Friedland/Workstreams/RECT-H3/2026-12-15/augmented-bins-at-infinity-and-cyclic-fractions/literal.log).
- **O**: remaining narrow original ranks for large d and smaller K, M<K+d−1 beyond existing gates, common-component conflicts, unrestricted graph existence and two-dimensional donor pools, general Gale, full H3, Lean and official acceptance. Other concurrently recorded whole fourth/fifth/sixth negative layers and wider leading bands are preserved; not reproved here.


- [Every fixed canonical band has a finite width complement](2026-12-15/fixed-band-finite-width-reduction/PROOF.md): M with explicit B(n,Y), minimal admissible a and Y=1. Actual peeled ordered cross pairs permit the large-residue projected tail. C arithmetic, no certified global finite complement.
- [Narrow quotient packet and cohort transport](2026-12-15/narrow-quotient-packet-and-cohort-transport/PROOF.md): M, explicit low-u capacity tests for all axes under their hypotheses, two-receiver high pencil subrange, and u=1 perfect cohort rays at arbitrary leading multiplicity. Remaining capacity and cohort failures, unrestricted H3 and official acceptance O.


<!-- h3-g52-multi-overlap-token-odd-cycle-20261215 -->
### 2026-12-15 JST — G52: 全混合狭予算局所階数、複数重複、個別共通線、奇数交代閉路の修復
- **M (G52A)**: M=K+d−1, M>K gives exact ORIGINAL rank at all ell (all M evaluated), d>=4 even for any subset p. Choose ordinary polynomial bin anywhere: if unique maximum choose it ordinary, otherwise two compatible derivative bins save one exponent. d=2,3 full evaluation uses prior G51E finite complement plus integral case. Combined G51D now all narrow private/full/augmented ranks without bounded-d gate. Therefore all mixed-count full-evaluation singleton ranks and all genuine fraction transversality (fixed quotient flags), apart from explicit square odd d=1 ell=2 loss.
- **M (G52B)**: q>=2 (q=floor(a/ell), a=min(p,ceil(K ell/(d+1))) original; q=floor((M+1)/ell) augmented), merge every natural derivative split run except at most one break before initial maximum. Predecessor penultimate vanishes in ideal module, natural-order induction makes leakage zero. Exponent cost <=K+2 independent of d; sufficient M>=K+2 even below former narrow gate. Augmented diagnostic not counted as genuine rows; original private/full still separate where outside their gates. q=1 not covered by multi-overlap.
- **M (G52C)**: token sets G_j induced by source-specific common-line colors tau(h); generic stacked quotient rank rho(J)=min(B,sum_{j in J}(K_j-|G_j|)+|union G_j|). Explicit rank checks imply G50B flags and exact G51 pools, even where common connected-component gamma fails. Unbounded local example B=3k+1, M=2k+1,k>=4: three distinct tokens, H={0,1,5}, F0={1,2}, F1={3,4}, F5={2,3}, g=6; pooled 18k+9, prior common component contains donor1. No global shape novelty claim.
- **M (G52D/E)**: s>=2 odd square d=1 donors in 2s private slots, exact 2Ks by first-order weighted cyclic Schur on s one-dimensional defects (any s, not only even). One odd donor plus K budgeted ordinary basis rows in one extra third slot has exact 3K by second-order Schur complement, no extra slack. Isolated 2-slot odd loss remains exactly one. Uses fixed quotient flag actions, not fictional independent rows.
- **C**: arithmetic layouts 55,025 narrow, 2,643 subset q>=2, 9,755 augmented q>=2; 400 exact normalized merged ranks (253 ordinary,147 augmented,205 multi-merge, max13 overlaps, no retries); nine actual token pools; 36 odd pairs,24 odd cycles length3/4/5,36 odd+ordinary. Overlapping counts, no new global tangent witnesses claimed. All 19 bundle files read back identical. Pinned [proof](https://github.com/miracleyacchi-lab/open-math-research/blob/a52095fc957caf167cc3f1208a099807e7cdf0a3/Friedland/Workstreams/RECT-H3/2026-12-15/multi-overlap-token-flags-and-odd-cycle-repair/PROOF.md), [dependencies](https://github.com/miracleyacchi-lab/open-math-research/blob/a52095fc957caf167cc3f1208a099807e7cdf0a3/Friedland/Workstreams/RECT-H3/2026-12-15/multi-overlap-token-flags-and-odd-cycle-repair/DEPENDENCIES.md), [theorems](https://github.com/miracleyacchi-lab/open-math-research/blob/a52095fc957caf167cc3f1208a099807e7cdf0a3/Friedland/Workstreams/RECT-H3/2026-12-15/multi-overlap-token-flags-and-odd-cycle-repair/THEOREMS.json), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/a52095fc957caf167cc3f1208a099807e7cdf0a3/Friedland/Workstreams/RECT-H3/2026-12-15/multi-overlap-token-flags-and-odd-cycle-repair/REPLAY.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/a52095fc957caf167cc3f1208a099807e7cdf0a3/Friedland/Workstreams/RECT-H3/2026-12-15/multi-overlap-token-flags-and-odd-cycle-repair/SHA256SUMS), [merge checks](https://github.com/miracleyacchi-lab/open-math-research/blob/a52095fc957caf167cc3f1208a099807e7cdf0a3/Friedland/Workstreams/RECT-H3/2026-12-15/multi-overlap-token-flags-and-odd-cycle-repair/check.log), [token checks](https://github.com/miracleyacchi-lab/open-math-research/blob/a52095fc957caf167cc3f1208a099807e7cdf0a3/Friedland/Workstreams/RECT-H3/2026-12-15/multi-overlap-token-flags-and-odd-cycle-repair/tokens.log), [odd repair](https://github.com/miracleyacchi-lab/open-math-research/blob/a52095fc957caf167cc3f1208a099807e7cdf0a3/Friedland/Workstreams/RECT-H3/2026-12-15/multi-overlap-token-flags-and-odd-cycle-repair/odd_cycle.log), [odd+ordinary](https://github.com/miracleyacchi-lab/open-math-research/blob/a52095fc957caf167cc3f1208a099807e7cdf0a3/Friedland/Workstreams/RECT-H3/2026-12-15/multi-overlap-token-flags-and-odd-cycle-repair/odd_ordinary.log).
- **O**: q=1 outside prior/narrow gates, M<K+2 outside prior gates, general token incidence, isolated odd chunk without joint gate, arbitrary feasible global graph/assignment, pair-source fractional pools, Gale, full H3, Lean and official acceptance. Parallel all fixed negative-band finite-width reductions and narrow quotient packet/cohort results preserved; finite complements and simultaneous unbounded n,Y remain there. Both ledgers read start/presave.


- [Sparse and multiblock leading-band transfer](2026-12-15/sparse-and-multiblock-leading-bands/LEDGER.md): M, one-receiver half-offset full-rank rays, and the true multiblock hard ray a=2n+1,b=4n²,c=b+1 for all n>=40 under the documented proof. Arithmetic controls only.
- [Near-square owner lift and bounded pencil torsion](2026-12-15/near-square-owner-lift-and-bounded-torsion/LEDGER.md): M, all strict dimensions in residue two (Y>=12,u>=2) and u=2,v=1 (Y>=14) in leading n=2. No finite extrapolation.
- [G51 actual chain rank proof and smaller widths](2026-12-15/g51-chain-rank-completion/PROOF.md): M+C, independent local original/private/augmented ranks throughout mixed narrow width, and [shared-label Cauchy](2026-12-15/g51-chain-rank-completion/SHARED_CAUCHY.md) below it under explicit gates. No priority asserted over G52. Common-functional/global graph, unrestricted Gale/H3, Lean and official acceptance still O.


- [Colored cohort and minimum-axis two-receiver transfer](2026-12-15/colored-cohort-and-minimal-two-receiver/LEDGER.md): M true colorwise shared rank with no w/Y cap under explicit geometry; separate M for u=2,v=Y−1, minimum a=2n+1,n≥3 (and the stated larger-axis gate). C reduced colored matrix and five normalized actual derivative certificates; arbitrary H3 and formal acceptance remain open.


<!-- h3-g53-universal-row-transport-and-genuine-lanes-20261215 -->
### 2026-12-15 JST — G53: 全許容寸法の整数輸送、分割森、実第三方向移送
- **M (G53A)**: all strict H3 shapes, balanced M_h∈{m,m+1}, K_h=B−M_h. Raw D_g=(K_g−1)(C−M_g)−(R−C), supply s_h=M_h(M_h−1), edge cap M_h(K_g−1) for h≠g. Integral allocation with column totals max(0,D_g), row totals ≤s_h always exists. Type-aggregation and exact low/high/total cuts; purely arithmetic, NOT arbitrary genuine tangent realization.
- **M (G53B)**: integer cycle cancellation leaves interior-edge forest. At most A−1 split M_h-row packets when no waste, A with waste. Does not by itself resolve common-component or joint geometry.
- **M (G53C)**: perfect-budget infinite mixed family A=pn,B=pt+1,m=(p−1)t−n+1,C=pm+1,R=nC,E=nL, n≥2,p≥max(3,n),t≥max(2n+1,n²+1). High demand cannot be represented by whole packets m,m+1, regardless of the choice of recipient graph. Obstruction to architecture, not to H3.
- **M+C (G53D)**: genuine original full tangent rank ABC for E≤floor(R/C)L, A≥3ceil(R/C), B−ceil(R/A)≥2ceil(R/C)−1. A≥2ceil(R/C) suffices under even C or stated odd singleton/triple gates. Equitable coloring and actual differences of omitted ordinary cross rows with retained B-arms transfer missing ranks between third-axis lanes; shared Y,v parameters by irreducible open intersection. The ENTIRE G53C obstruction family is proved H3 by this alternate route. No extra parity/divisibility/perfect-budget gate for A≥3T. No archive-wide novelty claim.
- **C**: 100000 type-cut arithmetic, 25000 all target count-cut arithmetic, 400 integral flows (3211 cycle cancellations), 1800 packet obstruction checks; 11 GF(1009) normalized lane checks, nine full original tangent rank checks. All 13 files read back identical. [proof](https://github.com/miracleyacchi-lab/open-math-research/blob/71d8ddfcb1dd8eddfbf3930495e0e85519900ebc/Friedland/Workstreams/RECT-H3/2026-12-15/universal-row-transport-and-genuine-lanes/PROOF.md), [dependencies](https://github.com/miracleyacchi-lab/open-math-research/blob/71d8ddfcb1dd8eddfbf3930495e0e85519900ebc/Friedland/Workstreams/RECT-H3/2026-12-15/universal-row-transport-and-genuine-lanes/DEPENDENCIES.md), [theorems](https://github.com/miracleyacchi-lab/open-math-research/blob/71d8ddfcb1dd8eddfbf3930495e0e85519900ebc/Friedland/Workstreams/RECT-H3/2026-12-15/universal-row-transport-and-genuine-lanes/THEOREMS.json), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/71d8ddfcb1dd8eddfbf3930495e0e85519900ebc/Friedland/Workstreams/RECT-H3/2026-12-15/universal-row-transport-and-genuine-lanes/REPLAY.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/71d8ddfcb1dd8eddfbf3930495e0e85519900ebc/Friedland/Workstreams/RECT-H3/2026-12-15/universal-row-transport-and-genuine-lanes/SHA256SUMS), [transport.log](https://github.com/miracleyacchi-lab/open-math-research/blob/71d8ddfcb1dd8eddfbf3930495e0e85519900ebc/Friedland/Workstreams/RECT-H3/2026-12-15/universal-row-transport-and-genuine-lanes/transport.log), [lane.log](https://github.com/miracleyacchi-lab/open-math-research/blob/71d8ddfcb1dd8eddfbf3930495e0e85519900ebc/Friedland/Workstreams/RECT-H3/2026-12-15/universal-row-transport-and-genuine-lanes/lane.log), [literal.json](https://github.com/miracleyacchi-lab/open-math-research/blob/71d8ddfcb1dd8eddfbf3930495e0e85519900ebc/Friedland/Workstreams/RECT-H3/2026-12-15/universal-row-transport-and-genuine-lanes/literal.json).
- **O**: universal geometric realization (not implied by feasible flow), joint fractional splits, remaining short-axis/negative-budget complement outside prior results, general Gale, full H3, Lean and official acceptance. Both ledgers read start/presave; parallel sparse/multiblock, near-square lift, G51 chain and colored-cohort/minimal-two-receiver retained.


<!-- h3-g54-genuine-derivative-cycle-circulation-20261215 -->
### 2026-12-15 JST — G54: 実導関数を用いた負予算の閉路移送
- **M:** [proof](2026-12-15/genuine-derivative-cycle-circulation/PROOF.md). 対角を除く整数割当を、未使用の真の導関数と既存 B-arm の差により実現。同じ第三方向ブロック内では流入と流出を同時に実現し、ブロック間では共通パラメータの非空開条件を交差させる。負予算の (n,Y) と送り先数が同時に無限となる明示族および複数の高レーンを含む一般の混合比条件を証明。
- **M（構成の限界）:** 短軸 (2n+1)・高レーン比 (1/v)（(v≥3)）の完全予算族では、同一ブロック内の送り元をすべて相異なるものにする構成は成立しない。長方形 H3 自体の反例ではない。
- **C:** ((7,19,33)), GF(1009), 真の正規化ブロック 11 個と元の接空間の full rank 4389/4389, [replay](2026-12-15/genuine-derivative-cycle-circulation/REPLAY.md).
- **O:** 重複する送り元を持つ閉路の同時実現、任意の整数輸送から実接空間への持ち上げ、一般非包含型 Gale、全域 H3、Lean・公式受理。


<!-- h3-g55-repeated-source-multi-receiver-20261215 -->
### 2026-12-15 JST — G55: 同じ送り元を再利用する実接空間の同時移送
- **M:** [proof](2026-12-15/repeated-source-multi-receiver-lanes/PROOF.md). 短軸 a=2n+1 で 1 高レーンと k≤n 個の低レーンに同じ第一軸ラベルを再利用。共通ラベルの実ベクトルを保ったまま独立な方向を同時実現。G54 の相異なるラベル構成が失敗する比率 1/v の族を 3≤v≤n+1 の十分な幅で処理。余剰ゼロ以外も明示の仮定の下で処理。
- **M（構成の限界）:** 同一外部ラベル割当を守るモデルの k>n では各非特別受け軸に (k−n)ρ_g≤n² が必要。一般 H3 の反例ではない。
- **C:** 完全予算 (5,63,69) と余剰 80 の (5,44,48) で実接空間 full rank 21735/21735 と 10560/10560。両者とも正規化系も確認。 [replay](2026-12-15/repeated-source-multi-receiver-lanes/REPLAY.md).
- **O:** k>n、より短い軸と上の条件外の寸法、一般非包含型 Gale、全域 H3、Lean・公式受理。


<!-- h3-g56-rational-chain-repeated-source-repair-20261215 -->
### 2026-12-15 JST — G56: 有理関数鎖による多受信の共通商障害の回避
- **M (G56A):** n=floor(R/c)>=2,a>=2n+1,Y=E-nL>0; one high + k low repeated-source blocks, (k+1)Y<=L, explicit width gates (i)-(v). The k<=n restriction of G55 is absent. Actual external derivative chains with weights p_j(t)=prod_{i<=j}(s_i-t)/(r_i-t), d=ceil(k/n) hub vertices per missing dimension. After common denominator, the weights form polynomial basis of degree<=d-1; high genuine direction differences span powers t^{dj}. Thus their products give all k evaluations. Every omitted high ordinary is used in a reserved chain, no fictitious rows even at zero surplus. Extra inactive axes O permitted. Simultaneous real shared factor lifts: pairwise quotient surjectivity using shared U, independent transversals preserving all low radial ranks, generic high-rank and block open intersection, actual original abc-minor and bounded grid bridge.
- **M (G56B):** any n>=3 and ANY k>n, v=k+1, a=2n+1,b=(nv+1)t,c=vat-(a+b-2), t≡1-2n mod v, sufficiently large explicit width. H3 holds throughout this G54C perfect-budget ray for all such n,k, including arbitrarily many receivers; also n=2,k=4. G55 common-component obstruction bypassed by varying receiver quotient, not assumed false. No archive-wide novelty claim.
- **C:** 10 width-gate examples, 537 GF(1009) rational-chain checks (max k=101); four actual shared-Y/v normalized block ranks 3300,4788,7760,17000, residual exports 248,240,412,637. No giant literal full-tangent calculation claimed (analytic lifting only); optional fifth long test not counted. All 12 bundle files read back identical. [proof](https://github.com/miracleyacchi-lab/open-math-research/blob/7c1256e579a7e8377cf27efc01a3de3a411b72f1/Friedland/Workstreams/RECT-H3/2026-12-15/rational-chain-repeated-source-repair/PROOF.md), [dependencies](https://github.com/miracleyacchi-lab/open-math-research/blob/7c1256e579a7e8377cf27efc01a3de3a411b72f1/Friedland/Workstreams/RECT-H3/2026-12-15/rational-chain-repeated-source-repair/DEPENDENCIES.md), [theorems](https://github.com/miracleyacchi-lab/open-math-research/blob/7c1256e579a7e8377cf27efc01a3de3a411b72f1/Friedland/Workstreams/RECT-H3/2026-12-15/rational-chain-repeated-source-repair/THEOREMS.json), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/7c1256e579a7e8377cf27efc01a3de3a411b72f1/Friedland/Workstreams/RECT-H3/2026-12-15/rational-chain-repeated-source-repair/REPLAY.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/7c1256e579a7e8377cf27efc01a3de3a411b72f1/Friedland/Workstreams/RECT-H3/2026-12-15/rational-chain-repeated-source-repair/SHA256SUMS), [width checks](https://github.com/miracleyacchi-lab/open-math-research/blob/7c1256e579a7e8377cf27efc01a3de3a411b72f1/Friedland/Workstreams/RECT-H3/2026-12-15/rational-chain-repeated-source-repair/gates.log), [chain checks](https://github.com/miracleyacchi-lab/open-math-research/blob/7c1256e579a7e8377cf27efc01a3de3a411b72f1/Friedland/Workstreams/RECT-H3/2026-12-15/rational-chain-repeated-source-repair/chaincheck.log), [normalized ranks](https://github.com/miracleyacchi-lab/open-math-research/blob/7c1256e579a7e8377cf27efc01a3de3a411b72f1/Friedland/Workstreams/RECT-H3/2026-12-15/rational-chain-repeated-source-repair/check.log).
- **O:** single-hub capacity and other width gates (notably n=2 large k), remaining arbitrary ratios, unrestricted genuine geometric realization of G53 transport, general non-contained Gale, full H3, Lean and official acceptance. Both ledgers read at start and presave; G54/G55 preserved.


<!-- h3-g56-rank-conditioned-contact-obstructions-20261215 -->
### 2026-12-15 JST — G56: 非包含型Galeを直接調べる階数・接触条件
- **M:** [証明](2026-12-15/rank-conditioned-joint-contact-obstructions/PROOF.md)。旧ラベルを実際の低階数の点に固定した補助写像の全射条件。旧判定が成り立たない無限族で新判定を証明。二つの Grassmann 切断と真の radial kernel を組み合わせ、旧係数の張る階数が印付き最小行列階数未満なら、軸に追加制限なしでその関係を排除。
- **M:** 両側射影による接触空間の和の下界。対称 Hessian、入れ子の混合 Hessian の正確な積空間次元と、多列の接触シャドウを統合。共同運動の小さい側と大きい側の双方に別の必要条件。
- **C:** GF(1009) の接触積次元 2430 検算、補助階数の整数式 1000 検算。長方形 H3 の有限テンソル検算ではない。[再現手順](2026-12-15/rank-conditioned-joint-contact-obstructions/REPLAY.md)。
- **O:** 低階数切断が得られない高階数候補、列の追加増分の一般下界、未処理の非包含型の枝、全域 H3、Lean・受理。


<!-- h3-g57-uniform-direct-bands-and-gale-kernel-graphs-20261215 -->
### 2026-12-15 JST — G57: 全階数を排除する長軸域と実ラベルの核の条件
- **M:** [全階数の証明](2026-12-15/uniform-direct-bands-and-gale-kernel-graphs/PROOF.md)。ac≥28b² かつ E≥2L、または ac≥19b² かつ E≥3L なら、実接空間が全体を張る。短軸の別下限・縦横比の追加制限・Gale階数の上限なし。大きさが異なる接触部分空間を組み合わせ、印付き最小階数の境界でも補助写像の全射を確保。該当範囲の整数格子への接続を含む。
- **M（条件付き）:** [有理曲線による切断](2026-12-15/uniform-direct-bands-and-gale-kernel-graphs/RATIONAL_CUT.md) は階数低下の次数を計上し、単独の極も真の標本として加える。[核グラフによる階数の下限](2026-12-15/uniform-direct-bands-and-gale-kernel-graphs/FULL_RANK_GRAPH.md) は第三係数を独立とみなさず全radial条件を使用。固定短軸二族の薄い接触分岐も処理したが、寸法族全体の解決とは数えない。
- **C:** 解析に使う定数と15847件の寸法算術を厳密検算。[再現手順](2026-12-15/uniform-direct-bands-and-gale-kernel-graphs/REPLAY.md)。有限の接空間 rank witness とは別。
- **O:** 上記寸法域の外の一般高階数、全域の非包含型排除、長方形H3全体、Lean・公式受理。


<!-- h3-g57-r-two-hub-reciprocal-perfect-closure-20261215 -->
### 2026-12-15 JST — G57-R: 二中心受信構成と五軸の整数比完全予算族の全幅閉包
- **M (G57-R-A):** n>=2, a>=2n+1, Y=E-nL>0, one high + k low repeated sources, (k+1)Y<=L, explicit gates in §1. Two alternating high hubs and d=ceil(k/n) actual derivative chain vertices; rational weights span degree<=d-1 after denominator, fill all k evaluation lanes. Shared low factors realized with U0/U1 and pair quotient surjectivity, high labels jointly lifted within their actual W_h to both hubs with fixed projection fiber dimension >=2n+1. No fictitious recipient rows; full original minor and grid interpolation.
- **M+C (G57-R-B):** All strict a=5, n=2, c>L, Y>0, RL=cE, v=c/(R-2c) integer (necessarily v>=3), no further width/divisibility constraint. Original G54 ray: v>=15 analytic; v=3..14 exact affine tail reduction (120 residues) and all 16 residual shapes, 37 actual normalized GF(1009) block types. Additional gcd(5,2v+1)=5 branch: v>=67 analytic and 120 affine residues for v=7..62; 17 residual shapes incl 2 duplicate original, 7 additional shapes (15 verified blocks), two pinned earlier whole-layer certificates, others old or improved Hartogs gate. All 52 newly tested block types have exact full ranks; simultaneous-open lift in characteristic zero. Not a literal global matrix run.
- **M (G57-R-C):** ordinary Fiber–Hartogs theorem with Yh<=min(b-4,L-Y), replacing b-5, other gates unchanged. Stratify by proper union of predecessor first-span preimages, generic rank-drop codimension >=2; same integral kernel bundle and exact bilinear span. Closes (5,221,320) analytically; its large modular check is not claimed complete. Whole Y=3 and Y=5 results cited, not rerun. [proof](https://github.com/miracleyacchi-lab/open-math-research/blob/f6c60d5fe00e791323eaeff279466b4b726aee81/Friedland/Workstreams/RECT-H3/2026-12-15/two-hub-reciprocal-perfect-closure/PROOF.md), [dependencies](https://github.com/miracleyacchi-lab/open-math-research/blob/f6c60d5fe00e791323eaeff279466b4b726aee81/Friedland/Workstreams/RECT-H3/2026-12-15/two-hub-reciprocal-perfect-closure/DEPENDENCIES.md), [coverage](https://github.com/miracleyacchi-lab/open-math-research/blob/f6c60d5fe00e791323eaeff279466b4b726aee81/Friedland/Workstreams/RECT-H3/2026-12-15/two-hub-reciprocal-perfect-closure/coverage.log), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/f6c60d5fe00e791323eaeff279466b4b726aee81/Friedland/Workstreams/RECT-H3/2026-12-15/two-hub-reciprocal-perfect-closure/REPLAY.md), [theorems](https://github.com/miracleyacchi-lab/open-math-research/blob/f6c60d5fe00e791323eaeff279466b4b726aee81/Friedland/Workstreams/RECT-H3/2026-12-15/two-hub-reciprocal-perfect-closure/THEOREMS.json), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/f6c60d5fe00e791323eaeff279466b4b726aee81/Friedland/Workstreams/RECT-H3/2026-12-15/two-hub-reciprocal-perfect-closure/SHA256SUMS), [original finite](https://github.com/miracleyacchi-lab/open-math-research/blob/f6c60d5fe00e791323eaeff279466b4b726aee81/Friedland/Workstreams/RECT-H3/2026-12-15/two-hub-reciprocal-perfect-closure/finite.log), [v=3 finite](https://github.com/miracleyacchi-lab/open-math-research/blob/f6c60d5fe00e791323eaeff279466b4b726aee81/Friedland/Workstreams/RECT-H3/2026-12-15/two-hub-reciprocal-perfect-closure/finite3.log), [extra finite](https://github.com/miracleyacchi-lab/open-math-research/blob/f6c60d5fe00e791323eaeff279466b4b726aee81/Friedland/Workstreams/RECT-H3/2026-12-15/two-hub-reciprocal-perfect-closure/extra_finite.log).
- **O:** arbitrary nonreciprocal perfect-budget ratios, all other width gates, general overflows/surplus, general Gale/contact and all-format H3, Lean and official acceptance. Parallel G57 direct-band Gale paper preserved. Not an archive-wide priority claim. Start and presave ledgers read.


<!-- h3-g58-symmetric-hessian-radial-design-20261215 -->
### 2026-12-15 JST — G58: 完全対称Hessianとradial部分空間設計
- **M:** [全階数排除の証明](2026-12-15/symmetric-hessian-radial-design-and-short-axis/PROOF.md)。ac≥19b²・E≥2L、ac≥15b²・E≥3L、または ac≥13b²・E≥5L。矩形ではなく対称積全体を使い、印付き階数で補助全射の低端を強化。短軸の別下限・縦横比の追加上限・障害階数の上限なし。該当範囲で元の接空間から整数格子へ接続。
- **M:** [radial設計](2026-12-15/symmetric-hessian-radial-design-and-short-axis/RADIAL_DESIGN.md)。G57の固定短軸薄接触二族で純粋第二方向も排除。a=5ではm≤4、a=6ではm≤8の全射影型、p<c、明記した寸法族に限る。
- **M（特殊化の限界）:** [有理正規曲線の障害](2026-12-15/symmetric-hessian-radial-design-and-short-axis/RATIONAL_NORMAL_LIMIT.md)。短い第三軸の具体的無限族で、第一因子を一つの有理正規曲線に置く方法では元の接空間が全体を張れない。H3の反例ではない。
- **C:** 定数・17721寸法の算術、曲線の次数式1000点、radial条件2例を厳密検算。[再現手順](2026-12-15/symmetric-hessian-radial-design-and-short-axis/REPLAY.md)。有限接空間ランク証明ではない。
- **O:** Q<2全域、c<L全域、非包含型Gale・H3全域、Lean・公式受理は未解決。


<!-- h3-g58-r-homogeneous-width-extension-all-critical-budgets-20261215 -->
### 2026-12-15 JST — G58-R: 非整数有理比の同次幅拡張と全予算閉包
- **M (G58-R-A/B):** arbitrary strict c>L, noninteger R/c=n+u/v (gcd(u,v)=1), c=vQ, T=nv+u, m=av-T. Homogeneous actual normalized square Tm rank gate, plus actual local block rank implies b→b+av, every M_h→M_h+m; independent direct middle-space summands with common centre velocities/z via nonempty open intersection; no fictitious rows and actual integer-grid lift. s=T L-vE preserved; mL=TvQ+av(a-2)-s, Q(ms-av²)<av(a-2)-s bound s and reduce each fixed reduced ratio to finite arithmetic progressions of width steps, with finitely many sufficient Hom/seed checks. No truncation, applies arbitrary critical budget at fixed ratio.
- **M+C (G58-R-C):** 52 all-width exact-perfect (a,n,v,u) tuples, 34 at a=5,n=2 with 5≤v≤18, 2≤u<v/2 coprime; 18 at a=6..9 enumerated in PROOF §4. All 52 homogeneous ranks, 1105 perfect virtual base blocks and 5 direct actual block ranks confirmed GF(1009). One (7,16,28) local specialization failed, already covered by pinned whole Y=6 proof, next progression member is certified and width extension applies. No claim of a successful finite witness for that failed block.
- **M+C (G58-R-D):** all strict a=5,n=2,c>L formats with R/c=12/5,16/7,17/7,19/8,20/9,22/9, irrespective of any critical slack or width. Arithmetic 377 nonempty progressions, exact 826 virtual + 6 actual normalized blocks, Hom reused, no unresolved progression. These six strengthen part of the 52 families, not disjoint additions. Independent log-and-coverage arithmetic audit PASS, original GF ranks executed; all-seed replay optional and not claimed rerun. [PROOF](https://github.com/miracleyacchi-lab/open-math-research/blob/c65e607c9a786c778773937072489519123bf72c/Friedland/Workstreams/RECT-H3/2026-12-15/homogeneous-width-extension-all-critical-budgets/PROOF.md), [DEPENDENCIES](https://github.com/miracleyacchi-lab/open-math-research/blob/c65e607c9a786c778773937072489519123bf72c/Friedland/Workstreams/RECT-H3/2026-12-15/homogeneous-width-extension-all-critical-budgets/DEPENDENCIES.md), [THEOREMS](https://github.com/miracleyacchi-lab/open-math-research/blob/c65e607c9a786c778773937072489519123bf72c/Friedland/Workstreams/RECT-H3/2026-12-15/homogeneous-width-extension-all-critical-budgets/THEOREMS.json), [audit](https://github.com/miracleyacchi-lab/open-math-research/blob/c65e607c9a786c778773937072489519123bf72c/Friedland/Workstreams/RECT-H3/2026-12-15/homogeneous-width-extension-all-critical-budgets/audit.log), [replay](https://github.com/miracleyacchi-lab/open-math-research/blob/c65e607c9a786c778773937072489519123bf72c/Friedland/Workstreams/RECT-H3/2026-12-15/homogeneous-width-extension-all-critical-budgets/REPLAY.md), [hashes](https://github.com/miracleyacchi-lab/open-math-research/blob/c65e607c9a786c778773937072489519123bf72c/Friedland/Workstreams/RECT-H3/2026-12-15/homogeneous-width-extension-all-critical-budgets/SHA256SUMS), [surplus](https://github.com/miracleyacchi-lab/open-math-research/blob/c65e607c9a786c778773937072489519123bf72c/Friedland/Workstreams/RECT-H3/2026-12-15/homogeneous-width-extension-all-critical-budgets/surplus.log).
- **O:** universal Hom and seed ranks for arbitrary unbounded denominators and short axes; all-format H3, G50F, general non-contained Gale, Lean/official acceptance. Simplified velocity specializations fail for some ratios, not H3 defects. Start/presave ledgers read; independent parallel G58 symmetric-Hessian/radial paper preserved. No all-history priority assertion.


<!-- h3-g59-short-third-two-width-repair-20261215 -->
### 2026-12-15 JST — G59: 短い第三軸の二幅帰納と全幅基底
- **M:** [二幅の持ち上げ](2026-12-15/short-third-two-width-repair-and-seed-atlas/PROOF.md)。任意の a で c<L の全階数基底を +2,+2,+a で持ち上げる。難しい奇偶は均衡多重グラフと実ラベルの一次摂動で修復。幅が無限の各固定 a・差 c−b を、明示の多項式幅以下にある臨界階数区間の基底へ帰着。
- **M+C:** [4≤a≤10、c<L の全幅](2026-12-15/short-third-two-width-repair-and-seed-atlas/ATLAS_4_TO_10.md)を確定。既存 b≤3a に、真の接空間の厳密GF(1009)基底39件（最大は9,198,200、縮約11280/11280）を加え、無限の幅は解析帰納。局所の奇偶修復検算は別に4件。[再現](2026-12-15/short-third-two-width-repair-and-seed-atlas/REPLAY.md)。
- **M:** [直接Gale制約](2026-12-15/short-third-two-width-repair-and-seed-atlas/SHORT_THIRD_MOVEMENT.md)。c<L の小接触 m≤2 を明示範囲で排除し、Hessian支持片の旧radial交差を補助全射なしで判定。
- **O:** a>10 の一様基底定理、切替点での +a−1 持ち上げ、一般の小欠損と非包含型、全域H3、Lean・公式受理。


<!-- h3-g59-r-single-centre-cyclic-flow-20261215 -->
### 2026-12-15 JST — G59-R: Single-centre cyclic flow, all reduced numerators at most the short axis
- **M:** Strict c>L, R/c=T/v reduced, v>=2, T<=a: H3 for ALL permitted critical budgets and widths, with unbounded a,T,v. In particular all noninteger half-integral R/c. Assign T distinct centres per primitive third block using consecutive cyclic labels, balancing all loads to floor/ceil(R/a). Actual G58 radial normalization + one-centre pure-target differences gives integer max-flow; receiver ordinary/routed rows pack into coordinate lanes with distinct generic third marks. Rank-open intersection and actual integer-grid lift, not just a surrogate matrix. Every cut closed symbolically in v=2 and T>=2v+1; for v<T<2v use uniform fractional flow and balanced pair transfers, then integrality. Explicit unbounded-denominator family v,d>=3, (a,b,c)=(v+1,v(d-1)+1,v(v-1)(d-1)), R/c=(v+1)/v, all perfect.
- **M+C:** Only residual arithmetic cases v=3,T=5: (6,6,12),(6,7,15),(7,7,18),(9,9,33); v=4,T=7 none. Rigorous finite a,b bounds proved, then all 26 actual blocks and 832 cuts exact PASS. Independently sampled 3002 blocks across denominators 2..9 exact cut PASS, not used for uniform proof.
- **M (limited):** Integral v=1 permitted when s=TL-E>=T(T-1). If lower slack, active ordinary rows vanish, e.g. (12,36,170) at s=0 fails this particular architecture, not H3. Do not claim unconditional integral extension.
- **O:** T>a coupled multi-centre sources, integral low-slack branches not covered elsewhere, universal Hom/seed, G50F / general non-contained Gale, overall H3, Lean/official acceptance. Exploratory homogeneous nested-group/Cauchy attempts preserved, not proof dependencies. Both ledgers read at start and pre-save; parallel G59 short-third two-width proof and all earlier entries preserved. No all-history priority claim.
- Records: [PROOF.md](2026-12-15/single-centre-cyclic-flow-all-small-numerators/PROOF.md), [THEOREMS.json](2026-12-15/single-centre-cyclic-flow-all-small-numerators/THEOREMS.json), [verification.log](2026-12-15/single-centre-cyclic-flow-all-small-numerators/verification.log), [regression.log](2026-12-15/single-centre-cyclic-flow-all-small-numerators/regression.log), [REPLAY.md](2026-12-15/single-centre-cyclic-flow-all-small-numerators/REPLAY.md), [SHA256SUMS](2026-12-15/single-centre-cyclic-flow-all-small-numerators/SHA256SUMS), [EXPLORATORY.md](2026-12-15/single-centre-cyclic-flow-all-small-numerators/EXPLORATORY.md).

<!-- h3-g59-r-i-integral-mixed-width-20261215 -->
- **M (G59-R-I, integral addendum):** strict c>L, R/c=N integer: H3 at every critical slack if c is even OR a>=3N. Width-2 blocks use 2N distinct centres (a>2N). If c odd, one width-3 block plus width-2 blocks works for a>=3N; N>=3 uses G59-R §5, N=2 uses its strictly-positive uniform balancing lemma (K>=3). All global loads remain balanced by cyclic runs of variable length. No coprimality needed locally. In particular repair of (12,36,170) at perfect budget by width-2 blocks. Remaining integer branch for this construction: c odd, a<3N, NL-E<N(N-1); some formats already covered elsewhere. No full H3 claim. [INTEGER_ADDENDUM.md](2026-12-15/single-centre-cyclic-flow-all-small-numerators/INTEGER_ADDENDUM.md).


<!-- h3-g60-r-anchored-double-centre-three-width-20261215 -->
### 2026-12-15 JST — G60-R: Anchored double-centre packets; all integral and reduced denominator-three ratios
- **M:** Strict c>L, every critical R/c with reduced denominator 1, 2 or 3 now has H3 (2 was G59-R). All integer ratios including odd c, a<3R/c and zero slack; all denominator-three ratios including reduced numerator T>a. New width-three construction with a<T=3R/c<3a/2: each axis has one centre and T-a have two, cyclic assigns actual balanced global loads. Distinct single-centre receivers are anchors for double sources. Distinct centre velocities at anchor preserve both internal swaps, ordinary + internal fills two lanes; external velocity epsilon^(-1) pure routes two actual derivatives together, followed by unscaled internal rows and rank-open lift. Balance residual K' and route individual labels by exact integer max-flow. General cut proof: |H|>=3 trivial, singleton polynomial inequality, two-member cut except explicit bounded a=4,T=5,b<=20. All mixed width 2/3 blocks lift simultaneously as G59. General anchor/internal-packet lemma at arbitrary multiplicities preserved (not a general packing theorem).
- **M+C:** Only bounded new exceptions (4,12,15),(4,14,18),(4,16,21),(4,18,24),(4,20,27): 35 actual cyclic blocks, 280 exact cuts all pass. Supplemental raw actual normalized GF(1009) ranks for all 35 blocks plus four perfect integer-ratio odd-width blocks, 39/39 PASS; seeded 1001 width-three cut regression, short axis up to 90, all T mod 3. Finite exception proof uses the cuts; supplemental rank/sample checks are not premises of the uniform theorem.
- **O:** reduced denominators >=4 with T>a not covered elsewhere, general packet packing, general noncontained Gale/G50F, remaining short-third branches, H3 overall and Lean/official acceptance. Start and presave both ledgers read, all prior and parallel entries preserved. No priority over every earlier theorem claimed.
- Records: [PROOF.md](2026-12-15/anchored-double-centre-three-width/PROOF.md), [THEOREMS.json](2026-12-15/anchored-double-centre-three-width/THEOREMS.json), [check.py](2026-12-15/anchored-double-centre-three-width/check.py), [verification.log](2026-12-15/anchored-double-centre-three-width/verification.log), [rankcheck.py](2026-12-15/anchored-double-centre-three-width/rankcheck.py), [rankcheck.log](2026-12-15/anchored-double-centre-three-width/rankcheck.log), [regression.log](2026-12-15/anchored-double-centre-three-width/regression.log), [REPLAY.md](2026-12-15/anchored-double-centre-three-width/REPLAY.md), [SHA256SUMS](2026-12-15/anchored-double-centre-three-width/SHA256SUMS).

### RECT-H3: Short-third breakpoints and first-layer lanes (G60)

- **M+C:** Every strict short-third format (c<a+b-2) with (4≤a≤13). The (a=11,12,13) atlas uses 68 exact finite breakpoint ranks and 50 prior canonical-positive certificates, plus G59 width induction; two gaps at (a=14) close separately.
- **M:** Genuine shared-owner (+a-1) jump reduces actual old corank by at least one when it is positive and preserves full rank otherwise ((a≥10)); no expected-corank substitution. **C:** one literal full raw rank example across old corank 18.
- **M:** First-layer reciprocal/rounded lanes, short-axis extension for half-integral critical ratios, and an all-rank superquadratic strip. **O:** arbitrary non-contained obstructions and unrestricted H3 remain open; no official acceptance claim.
- [Proofs](2026-12-15/short-axis-breakpoints-and-first-layer-lanes/PROOF.md) · [Dependencies](2026-12-15/short-axis-breakpoints-and-first-layer-lanes/DEPENDENCIES.md) · [Theorems](2026-12-15/short-axis-breakpoints-and-first-layer-lanes/THEOREMS.json) · [Research ledger](2026-12-15/short-axis-breakpoints-and-first-layer-lanes/LEDGER.md) · [Replay](2026-12-15/short-axis-breakpoints-and-first-layer-lanes/REPLAY.md) · [SHA256](2026-12-15/short-axis-breakpoints-and-first-layer-lanes/SHA256SUMS).


<!-- h3-g61-r-mobius-multislot-flag-ranks-20261215 -->
### 2026-12-15 JST — G61-R: 有限追加評価による独立再証明と多枠の交差条件
- **M（独立再証明）:** G50F の一枠条件 M>=K+d を M+1 評価から普通行を一つ除き、M 個の実ラベルだけでメビウス変換により再証明。G51A と G52 に既出の範囲であり、新規範囲とは数えない。
- **M:** 多枠次元 h の診断を、実多項式行列の h 個の次数低下と最高係数検査で実現。明示の no-wrap/cut compatibility と bin width 条件の下、任意 h に対する augmented rank min(M(d+1)+dh,K ell) を証明。診断は実接空間の予算に加えない。任意の切断、テンソル積旗の同時実現はなお OPEN。
- **C:** 99 構成的有限体例、524 一枠の独立正規化検算、180 多枠 GF(1009) 検算（h=2..11）、2980 算術 gate。有限検算を一般証明と区別。**O:** 全域の長方 H3、一般 Gale、global packet/graph、Lean・公式受理。
- [PROOF.md](2026-12-15/mobius-multislot-flag-ranks/PROOF.md) · [DEPENDENCIES.md](2026-12-15/mobius-multislot-flag-ranks/DEPENDENCIES.md) · [THEOREMS.json](2026-12-15/mobius-multislot-flag-ranks/THEOREMS.json) · [REPLAY.md](2026-12-15/mobius-multislot-flag-ranks/REPLAY.md) · [SHA256SUMS](2026-12-15/mobius-multislot-flag-ranks/SHA256SUMS).

### RECT-H3: Multi-shared descent and quadratic short-third widths (G61)

- **M:** A literal multi-shared +2,+2,+a step decreases actual corank by at least min(ν,J,a−3), for all a≥4 and positive J in the short-third regime.
- **M using archived small-width rank:** Every short-third gap and parity at a≥20000 and b≥ceil(a²/2+3a). The least-residue final plateau closes from its first width at a≥287; arithmetic searches, not new rank experiments, bridge the finite starting inequalities. Separate no-seed theorem: b≥ceil(a³/2−a²) for every a≥4.
- **M:** Quantitative Farey first-layer gate, including all first-layer deficits below the stated shrinking square margin. **M+C:** complete gap c−b=8 at a=14 using two new exact derivative bases, and one raw Möbius rank 2160/2160.
- **O:** Moderate short widths, unrestricted long-third, and general non-contained Gale exclusion. No official checker acceptance.
- [Proofs](2026-12-15/multi-shared-descent-and-quadratic-short-axis/PROOF.md) · [Dependencies](2026-12-15/multi-shared-descent-and-quadratic-short-axis/DEPENDENCIES.md) · [Theorems](2026-12-15/multi-shared-descent-and-quadratic-short-axis/THEOREMS.json) · [Research ledger](2026-12-15/multi-shared-descent-and-quadratic-short-axis/LEDGER.md) · [Replay](2026-12-15/multi-shared-descent-and-quadratic-short-axis/REPLAY.md) · [SHA256](2026-12-15/multi-shared-descent-and-quadratic-short-axis/SHA256SUMS).


## 2026-12-15 — G62-R / G62-F: sheared multi-slot singleton without G61C cut gates

Status M: explicit paper-level proof, pending independent review; C: exact constructed finite-field rank 350/350. Not global H3, not Lean, not accepted by upstream.

G62-R: for M>=K+d, 1<=d<K-1, 1<=ell<=M, 0<=h<=ell, generic genuine normalized singleton S has rank after diagnostic augmentation by D tensor U equal to min(M(d+1)+dh,K ell), for arbitrary fixed h-plane U. Removes G61C no-wrap, cutoff and derivative-only saturation gates. Exact incidence-width alternative given in proof. G62-F: quotient by arbitrary fixed V tensor A, then add D tensor B; expected rank with only dim(B/(A intersect B)) additional third dimensions. Does not resolve simultaneous global residual realization. Prior single-slot coverage credited to G51/G52.

Remaining: universal gluing/ownership, arbitrary non-flag residuals, width failures, alternating/M=K, high-rank noncontained Gale, short axis and other independently recorded obstructions. No promotion of official H3.

[Detailed proof, dependencies, replay and checksums](2026-12-15/sheared-multislot-no-cut-gates/PROOF.md).

### RECT-H3: Transpose frames and near-2a shared descent (G62)

- **M:** Entire first layer 0<E−L<L for each fixed ε>0 and sufficiently large a, at b≤(4/3−ε)a² (nonempty bound). The exact radial excess strengthens the independently audited 1.1-square theorem and removes its old zero-margin square obstruction. No prescribed Gale rank.
- **M:** Short-third descent at positive J and L−c≥2 pays min(ν,J,2a−2ceil(sqrt(a))−4). At a≥60000 the critical width threshold is asymptotic to a²/4 for every gap and parity; all widths for 1≤L−c≤7.
- **M:** Arbitrary-color pure-arm interpolation and independent pure-second routing under the stated capacity. **C:** Raw fixed GF(1009) rank 924/924 (det 563) at one perfect high-J jump; local exact certificates are separate.
- **O:** Arbitrary moderate short widths, remaining high-aspect first-layer and higher-layer long-third formats, and unrestricted non-contained Gale exclusion. No official acceptance.
- [Proofs](2026-12-15/transpose-frames-and-near-two-a-descent/PROOF.md) · [Dependencies](2026-12-15/transpose-frames-and-near-two-a-descent/DEPENDENCIES.md) · [Theorems](2026-12-15/transpose-frames-and-near-two-a-descent/THEOREMS.json) · [Research ledger](2026-12-15/transpose-frames-and-near-two-a-descent/LEDGER.md) · [Replay](2026-12-15/transpose-frames-and-near-two-a-descent/REPLAY.md) · [SHA256](2026-12-15/transpose-frames-and-near-two-a-descent/SHA256SUMS).


## 2026-12-15 — G63-R / G63-P: shared-chain anchored ordinary transfers

M: explicit local paper-level proof. C: 200/200 exact normalized GF(1009) ranks below M>=K+d, all actual ordinary transfers; 139 expected ranks, 61 stated lower-bound-only, 179 multislot, 7 below M>=2d. No Lean, global H3 or external acceptance claim.
For arbitrary partition K into j=K-d positive chain lengths m_nu and 0<=h<=ell<=M, r_nu=[M+h-m_nu(M-ell+h)]_+. G63-A generic lower bound K ell-[sum [r_nu-m_nu]_+ -(M-K)]_+, M>=K. G63-R if count(r_nu>m_nu)<=M-K, generic lower bound min(K ell,K ell+M-sum r_nu). Exact expected rank when no clipping or full ambient when sum r_nu<=M. New first-order transfer with shared path labels and true spare recipient anchors preserves YW,YTW (hence diagnostics) to first order; independently transfers each ordinary donor row, no fake rows. Arbitrary chain sizes including 1. Thin width M=K+1 unbounded h family and two-level quotient corollary. G51 shared-label ranks and disjoint-pair repair credited.
O: arbitrary partition/anchor and clipping complement, M=K alternating, non-flag residual/global graph, high-rank Gale, short axis, full H3. See PROOF.md, DEPENDENCIES.md, REPLAY.md.

M (G63-P): remove the count gate for the general lower bound. Put A=sum [r_nu-m_nu]_+, B=sum [m_nu-r_nu]_+, tau=M-K, C_tau=sum of top tau [r_nu-m_nu-1]_+ (pad zero). Corank <=max(0,[A-tau]_+-min(B,C_tau)) for EVERY partition and M>=K. Allocate anchors to the largest deficits, other ordinary spares to unanchored deficits first, then transfer only to anchored deficits. This also covers some q>tau exactly and recovers G63-R when q<=tau. C: additional 100/100 partial-anchor exact normalized cases that fail the full anchor count (19 expected, 81 lower-bound-only, 87 multislot); six exact thin-width family cases (up to rank 1640). Thus 306 recorded checks across three runs, not a global H3 proof.

[Detailed proof, dependencies, replay, and checksums](2026-12-15/shared-chain-anchored-ordinary-transfers/PROOF.md).


## 2026-12-15 — G64-Q / G64-O / G64-R: quadratic cap and rational block colors

M: quadratic cap for ALL normalized choices with v quadratic (completed polynomial derivative+diag generic exact cap K ell-R*, balanced j=K-d path lengths; total min(K ell,K ell+M-R*)). Open dense balanced pencil orbit proved by explicit stabilizer dimension j^2. Strict gap cannot be fixed by quadratic-only transfers. G63-R with balanced gate attains quadratic cap. Not H3 obstruction.
M: exact O(K)-candidate optimization of G63-P corank bound over ALL partitions: split sorted parts at min(M-K,K-d), balance both groups at fixed respective totals. Not exact unrestricted rank.
M: rational common velocity v=sum lambda/(T-p) yields genuine generic lower bound sum_(b,c) min(m_b,d_b(k_c+chi_c)+x_bc) with sum m_b=K,sum d_b=d, d_b in {1,m_b-1}, m_b>=2, column k_c sum M, row x sums>=m_b. Such group partitions exist for every permitted M,K,d; choose arbitrary allocations. Independent block/slot rank by Cauchy (simple) and distinct hyperplanes (saturated). Full rank criterion for allocations, unbounded M=K through M<K+d family for all h, strictly beyond quadratic cap (not archive-wide novelty claim). No extra true tangent rows. Arbitrary quotient geometry not inferred.
C: quadratic cap comparison 180/180; cubic exceeds cap 180/180, 158 expected, random arbitrary velocity 179 expected; analytic rational theorem 100 strict-cap saturating +60 arbitrary simple allocations +91 mixed allocations confirmed. G63 optimizer arithmetic separate. No finite-to-infinite inference.
O: universal allocation/remaining local ranks, global quotient/graph/Gale, short axis, exact H3, Lean or acceptance.
C: exact enumeration optimizer 10000 cases, including 9 improvements over fully balanced. Random-velocity 17/18 at (9,9,1,2,0) is consistent with the known odd square alternating exception; retained. Rational rank tests total 251 exact witnesses, not all full ambient (100 strict-gap full, others test computed sums).

[Detailed proofs, dependencies, replay, and checksums](2026-12-15/quadratic-cap-and-rational-block-colors/PROOF.md).

### RECT-H3: Complete short-third at a≥581 and fixed higher-layer bands (G63-Gale)

- **M+C (C is integer starts only):** All strict short-third formats c<L with a≥581, every allowed width, gap, and parity. The fixed-active mixed-Schur chart gives the new b≥17a band and canonical positive/equality covers b≤17a. Independent replays: 10,213,284 uncapped and 695,704 capped integer start cases; no new finite tangent rank is taken as a general proof.
- **M:** Fixed ratio band beyond E=2L up to (2+η)L through (4/3−ε)a², and complete fixed higher ratio layers under the explicit aspect gates. In particular the entire 2L≤E≤3L layer holds at b≤((3+sqrt(5))/6−ε)a² for sufficiently large a. These are literal rank conclusions, not numerical extrapolation.
- **M:** Arbitrary-integral and upper color literal pencils; optimized existing G63-P *local* bound. **C:** 12 literal auxiliary finite-field ranks, max 897/897.
- **O:** Remaining short formats with a<581, long-third formats outside established bands, unrestricted non-contained Gale exclusion. No official acceptance.
- [Proofs](2026-12-15/linear-width-and-upper-color-second-layer/PROOF.md) · [Dependencies](2026-12-15/linear-width-and-upper-color-second-layer/DEPENDENCIES.md) · [Theorems](2026-12-15/linear-width-and-upper-color-second-layer/THEOREMS.json) · [Research ledger](2026-12-15/linear-width-and-upper-color-second-layer/LEDGER.md) · [Replay](2026-12-15/linear-width-and-upper-color-second-layer/REPLAY.md) · [SHA256](2026-12-15/linear-width-and-upper-color-second-layer/SHA256SUMS).


### RECT-H3 G65-R/H/S/O/C: independent common block ranks and exact collision transfers (2026-12-16 JST)

M: independent block rank opens in one common genuine parameter space (not shared color constraint). Exact expected rank of every hyperplane block with arbitrary h,n>=m and simple block except explicit single-block exceptions, via pure color pairs and free-spare odd-bin repair. For every >=2-block simple/hyperplane composition, rank >=sum min(m_b ell,d_b(M+h)+n_b). Optimize ordinary spares to corank <=[sum [m_b(ell-1)-d_b(M+h)]_+-(M-K)]_+. Optimal scalar composition: if K>=2d use d balanced simple groups; if K<=2d use K-d balanced hyperplane groups. Closed form, no search. Exact all local ranks for divisible K/d (K>=2d,d>=2), and outside explicit mixed-sign bands; within band when positive deficit <=M-K. Not global H3.
M: special diagnostic case (M,K,d,ell,h)=(4,4,1,3,3) actual generic augmented rank 10/11: common line in four ordinary/derivative quotient planes, via interpolation. M=5 with W supported on four has restriction-only failure. Odd square existing. Not H3 counterexample.
M: slope-collision exact commuting GL label transfer preserves normalized W, D, DD rows; conditional independence gate, no spare anchors necessary but no general mixed-band closure.
C: 253/253 exact normalized rank tests (73 parity repair,120 mixed,60 hyperplane), 10000/10000 exact cost composition DP comparisons. Collision: 120/120 increased their actual base rank, 119/120 base retained, 117/120 full planned gain, 45/120 expected rank (exploratory). Diagnostic exception 20/20 rank 10/11.
O: mixed-band complement, base/recipient rank gates at collisions, global quotient/graph/Gale, short axes, full H3, Lean/acceptance.

[Proof, dependencies, replay and checksums](2026-12-16/independent-block-rank-and-collision-transfers/PROOF.md).

### RECT-H3 G66-Gale: Complete short-third and unbounded ratio coefficient three (2026-12-16 JST)

- **M+C: COMPLETE short-third branch.** Every strict 4≤a≤b<c<L has full critical actual tangent span and the H3 bounded integer-grid witness. Union of pinned a≤13 proofs, complete first-width scans at a14–62 with 360 actual q=1 packet certificates and 15 supplemental cluster/excess bases, exact seed arithmetic at a63–1017, and the archived all-width large-a proof. No unproved short-third cases remain in this paper argument.
- **M:** For fixed ε>0, sufficiently large a and Q=E/L, κ=Qb/a²≤3−ε implies H3 with no upper bound on Q and all support ranks including p=c. Full actual moving-subspace correction, transpose jets, degree-three lex excess; no finite experiment supports this general theorem.
- **C:** Fixed logs include complete scans, checks of actual clean packets and all supplemental integer inputs. Archived raw-rank certificates are inherited, not asserted as proof outside their original finite bases.
- **O:** Long-third cases outside proved bands, unrestricted H3, Lean and official acceptance. Complete short-third does not imply complete Friedland.
- [Proofs](2026-12-16/complete-short-axis-and-unbounded-ratio-three/PROOF.md) · [Dependencies](2026-12-16/complete-short-axis-and-unbounded-ratio-three/DEPENDENCIES.md) · [Theorems](2026-12-16/complete-short-axis-and-unbounded-ratio-three/THEOREMS.json) · [Research ledger](2026-12-16/complete-short-axis-and-unbounded-ratio-three/LEDGER.md) · [Replay](2026-12-16/complete-short-axis-and-unbounded-ratio-three/REPLAY.md) · [SHA256](2026-12-16/complete-short-axis-and-unbounded-ratio-three/SHA256SUMS).


### RECT-H3: G66-C/F/U genuine color flow and alternate short-surplus bridge (2026-12-16 JST)

M: normalized local color rank B=sum min(K,(d+1)k_c+d chi_c), arbitrary coloring, independent common opens; genuine rational DD full spark even with collision classes size<=d. New exact third-axis transport by coincident p,q derivative rows, donor rank after deleting ordinary rows and recipient rank after adding ordinary rows proved by Cauchy; no spare labels, no conditional independence gate. Integral flow cap donor min(s,k), edge k_recipient, recipient min(u,(d-1)k); rank >=B+F. Expected LOCAL rank for all M>=K, ell,h when d>=3,K>=d(d+1), or d=2,K>=9, additional q=d-1 gate in proof. Combine with G65. Flag quotient corollary only. C: 280 exact generic/constructed GF(1009) checks, 40 focused repeated-anchor/full-donor-deletion checks; no finite-to-infinite inference.
M+C(arithmetic): all strict short-third widths and gaps for a>=41, replacing a>=581, via adaptive chart gates and sharper concavity deletion e=[sigma-(R-r0)]_+ compensated by first-critical actual surplus; uses pinned b<=3a, canonical positive/equality, G61 and G63-Gale literal descent. 333506 arithmetic tracks checked, 333171 succeeded, 335 failed all a<=40. 398 individual seed successes with nonzero loss paid by target slack. No new global finite tangent rank tests; all widths follow via induction.
O: smaller a unresolved tracks (not defects), unrestricted long-third H3, noncontained Gale, global simultaneous quotient/ownership, residual local bounds, Lean/acceptance. No assertion full H3.
Concurrent update: at save head 1143b1e84bb5064a036af022f064d35b68c583e2, G66-SHORT-COMPLETE records complete short branch for all a>=4 via its separate atlas, and G66-GROWING-Q covers high Q with coefficient <=3-epsilon. Preserve that result; G66-Short here is alternate proof route, not remaining short counterexamples or priority claim. Long-third is the combined ledger's remaining main target.

[Proofs, alternate short-axis bridge, dependencies, replay and checksums](2026-12-16/color-flow-and-short-surplus-bridge/PROOF.md).


### RECT-H3 G68-A/F/U/R/T: arbitrary fixed diagnostics and genuine whole-label transfer (2026-12-16 JST)

M: arbitrary FIXED ambient B0 subset V tensor Z and coefficient T subset C^d tensor Z, not only flags/products, with explicit simultaneous torus limit to color profiles a_c,h_c. Same normalized color opens, actual ordinary collision maxflow for each profile, bound sum min(K,a_c+h_c+(d+1)k_c)+F, arbitrary subset p of M genuine evaluations (unused source columns retained), any ell. Expected local rank min(K ell,p(d+1)+dim B0+dim T) when every K-a_c>=theta(d), theta(2)=8, theta(3)=11, theta(d>=4)=d^2; basis-free max ambient slice width A_* permits K-A_*>=theta. Greedy descending remainders give sharper thresholds than G66; diagnostic shapes arbitrary. G68-R exact multi-slot residual transversality to arbitrary fixed probes under same bound; G50A subset rank and G50F augmented intersection gate under G50B fixed-map hypotheses and K>=theta, M>K. Cyclic fractional pool applies with OTHER G50B/F gates; arbitrary global graph not inferred.
M: distinct-slope whole-label genuine ordinary+derivative transfer from saturated donors (no fixed ambient auxiliary in donor, or common B_i contained in target) into recipients INCLUDING k=0. One outgoing label per donor, K>=(d+1)(k_rec+number_donors)+h_rec (or common quotient width); gain min(recipient deficit,sum min(d+1,donor surplus)). Independent relation subspaces and GL(V) recipient open; not automatically compatible with ordinary maxflow.
C: 210 exact graded+nongraded profile tests (60 nonzero flows, 161 expected bounds, 48 nongraded strict gains), 90 distinct-slope whole-label tests (40 empty recipient,57 multiple donors), 80 subset tests (see log); no new global literal full tangent ranks. H3, arbitrary global conditioned variable freedom, graph, noncontained Gale, Lean/acceptance remain O. Inherited concurrent short-third completion preserved.

[Proofs, dependencies, replay and checksums](2026-12-16/arbitrary-fixed-diagnostics-and-whole-label-transfers/PROOF.md).


### RECT-H3: Affine-fiber excess, stationary exclusion, and genuine split transfers (2026-12-16 JST)

- **M:** For sufficiently large a (depending on fixed epsilon>0), strict c>L, and Qb/a^2<=3+2 sqrt(2)-epsilon, the true tangent span is full without a ratio-layer or Gale-rank restriction. Exact affine-fiber excess and old-label evaluations replace the one-component shadow.
- **M:** In every strict c>L format, no genuine nonradial generic tangent relation is stationary in the first factor. A separate rational cubic proof gives local pure-second interpolation and an alternate stationary proof for a>=13. This excludes the stationary branch, not all non-contained Gale obstructions.
- **M (conditional):** Sourcewise vertical openness allows distinct normalizing tokens; the genuine d=1 derivative split permits multiple receivers under explicit rank and ownership gates. No general d>=2 graph theorem.
- **M+C:** All c>L formats whose reduced denominator of R/c is at most four (using pinned earlier widths plus the new width-four analysis). The even long-axis quarter-step theorem also permits unbounded reduced denominator with an odd T in (a,2a) satisfying 4E<=TL and Tc<=4R. The finite replays are distinguished from the paper proofs.
- **O:** Unrestricted H3 and nonstationary non-contained Gale outside covered ranges, universal global layouts, formal or official acceptance.

[Proofs, dependencies, replay and checksums](2026-12-16/affine-fiber-and-split-global-ranks/PROOF.md).

Follow-up (same parallel pass): **M**, for each fixed bound Q0, all 1<=Q<=Q0 at sufficiently large a, with no aspect restriction, via independent actual graph/Kronecker quotient realizations; **M**, exact all-support contact inequality, not a complete growing-Q exclusion. [Proof update](2026-12-16/affine-fiber-and-split-global-ranks/PROOF.md).


### RECT-H3: G69 minimal tensor-contact cut and growing-ratio band without aspect gate (2026-12-16 JST)

- **M (G69-C):** First actual tensor deficiency cut $tgm>zD_t$ in the genuine contact spaces yields a nonzero old coefficient tuple with rank $e\le tm-D_t\le m+(t-1)m w_Z/z$. Whole selected contact planes are independent modulo selected radials under explicit Schubert incidence on disjoint groups of generic second marks, not on independently generic contact planes. Reuses MOVING_RADIAL at both supports and credits LINEAR_Q scalar-nullity compression.
- **M (G69-S):** Along any sequence with $a\to\infty$, $Q\to\infty$, $Q=o(a)$, $b/a\to\infty$, bounded $m/a$ is impossible at both supports; selected count $t\le(1+o(1))Q+1$, old coefficient rank $e\le(2+o(1))m$. The genuine sequential incidence is contradictory because its RHS is $O_C(Qab+a^3)=o(a^2b)$, no upper aspect restriction.
- **M (G69-G):** For every fixed $0<\epsilon<1$, sufficiently large $a$, strict long-third and $Q^2\le(1-\epsilon)a$ imply actual full tangent rank and official integer-grid witness. Large contacts use the pinned actual graph quotient realizations with $q(1+k)\le a$; small contacts use G69-S. Bounded Q and low coefficient cases use pinned existing proofs. All aspect ratios, growing Q, no parity or denominator gates. No explicit finite first-axis threshold.
- **O:** $Q^2/a$ approaching 1 without fixed margin or exceeding 1 outside other coverage, remaining small first axes, unrestricted H3, Lean/official acceptance. Analytic proof, no new finite rank tests. No archive-wide priority claim.

[Proof, dependencies, theorem register, review](2026-12-16/minimal-contact-cut-growing-ratio/PROOF.md).


### RECT-H3: Exact contact flag, additive long-axis band, and split lifts (2026-12-16 JST)

- **M:** At sufficiently large first axis, full actual tangent rank for c−L≥1000(a+b/a); direct sufficient gates D=c−L≥200a and QD≥200L. In particular c/L≥1+epsilon for any fixed epsilon>0, sufficiently large a and all b. No Gale support gate or aspect bound.
- **M:** Moving-subspace correction makes the relevant small contact sets independent up to the minimum of two actual projection losses. Matched-graph quotient gives Q≤a/1000 for sufficiently large a, all widths. The full-spark outer-code theorem permits dependence between the code and original marks.
- **M (conditional):** Balanced terminal-order repair and separated actual velocities allow higher-dimensional splits with explicit numerical and ownership gates. Genuine cyclic cluster swaps cover all stated offsets but are not universal.
- **M:** Uniform four-owner near-diagonal theorem for any t=c−L≥1 under 2b>(at−1)(2a−4+t) (or the stated rank/width gate), all parity and first-axis cases therein.
- **C:** Symbolic flag rewrites and finite exact routing budget controls only; no finite rank experiment is used for these general results.
- **O:** The remaining thin long-third band, small first axes outside earlier coverage, and the unrestricted H3 conclusion; no Lean or official acceptance claimed.

[Proofs, theorem statements, dependencies and replay](2026-12-16/exact-contact-flags-and-additive-band/PROOF.md).


### RECT-H3: all sufficiently large first axes (2026-12-16 JST)

- **M:** The genuine near-diagonal sector is complete for a≥200000, all t=c−L≥1, and b≥100000(a+t). Hamilton-chain visibility, private middle-column pooling, exact circular Hall transport, small-gap routing, and controlled first-gap four-label collisions are separate parts of the proof. No finite experiment is used.
- **M:** There is one absolute a₀ such that every strict admissible triple with a≥a₀ has full actual tangent rank and an official bounded integer-grid witness. Proof: reduce a countersequence to b/a→∞ by quadratic aspect; short and diagonal cases were closed; the additive long-third proof eliminates t≥1000(a+b/a); otherwise (a+t)/b→0 so the explicit sector applies. No support, aspect, gap, parity, or layer condition on b,c survives.
- **O:** The threshold is not effective in this paper and the remaining bounded first axes have not been exhausted; this is not a finite leftover in (a,b,c). No Lean or official acceptance claimed.

[Proof, three sector manuscripts, dependencies and review](2026-12-16/all-large-first-axes/PROOF.md).


### RECT-H3: fixed first axes and finite possible exception set (2026-12-16 JST)

- **M:** For each fixed a≥4, sufficiently large b (depending only on a) covers every admissible c. The near-diagonal fixed-axis construction, genuine five-row two-batch quotient, asymmetric nodal and nodal-gauge arguments, and genuine old-code growth exhaust every limiting c/b and E/b, including both endpoints.
- **M:** Combined with the previous all-large-a result, the set of triples not covered is finite. Equivalently there is a single finite threshold on b beyond which every admissible a,c is covered. No numerical last width is asserted and no claim is made that any exception exists.
- **C:** Exact rational overlap and scalar incidence gap replay. No finite rank computation is invoked to replace any general step.
- **O:** Explicit numerical bounds, or complete exclusion of the finite remainder; Lean and official acceptance not attempted.

[Proof, genuine quotient and nodal manuscripts, dependencies, and replay](2026-12-16/fixed-axis-and-finite-exception-reduction/PROOF.md).


### RECT-H3: G70 effective near-diagonal band by unit transport (2026-12-16 JST)

- **M:** For every strict long-third a>=5, if b>=a(100000a^2+2a)^2+1000a^2+100 and 1<=t=c-(a+b-2)<=b/(10^6 a^4), actual full tangent rank and official bounded integer-grid witness follow. Explicit, conservative constants; no parity or divisibility restriction. Uses genuine SECTOR §§1–3, with independent weighted Hall transportation and exact unit correction along a connected receiver graph, rather than large multiplicities of packet sizes.
- **C:** All 26 small-owner offset/tree certificates checked by exact finite combinatorics, not tangent rank computation.
- **O:** This complements the concurrent non-effective finite-exception reduction; numerical global thresholds, elimination of its finite remainder, Lean and official acceptance are still open.

[Proof and exact graph certificates](2026-12-16/fixed-first-axis-unit-transport-near-diagonal/PROOF.md).


### RECT-H3: explicit finite box (2026-12-16 JST)

- **M:** All strict formats with a≥10^8 have actual full critical tangent rank, using explicit ratio, width, contact, lex, and sector inequalities. An independent first-axis proof with more conservative threshold 10^26 is archived separately.
- **M:** For a≥5 and c>L, b≥(100a)^12 gives full actual critical tangent rank by the effective five-row, old-code, and nodal inequalities.
- **M:** Combining the two bounds with the archived a=4, short-third and diagonal theorems, possible remaining exceptions lie in 5≤a<10^8, a≤b<(100a)^12, L<c<(a−1)(b−1). In particular b<10^120. This is an explicit bound, not enumeration or proof of the residual region.
- **O:** Remove the remaining finite cases by uniform theorems and exact certificates as needed; no Lean or official acceptance asserted.

[Proof, effective papers, review and checksums](2026-12-16/effective-finite-box/PROOF.md).


### RECT-H3: G71/G72 distributed integer transport and smaller effective box (2026-12-16 JST)

- **M (G71):** For every strict long-third a>=5, t=c-(a+b-2)>=1, b>=200a(a+t) implies actual full critical tangent rank and official integer-grid witness. Improves G70's effective threshold and gap range; uses genuine SECTOR §§1–3, exact Hall for the complement of a two-edge-per-owner graph, two nonadjacent pairs of consecutive packet sizes (credited to the fixed-axis package), and distributed signed balancing O(a+t) instead of tree correction. No rank computations.
- **M (G72, relative to pinned finite geometric inequalities):** For a>=9, b>=(100a)^6 covers every strict long-third c. Reuses the effective outer-width incidence estimates with quantitative lower contact growth and G71 in the near-diagonal branch. For a<=8 retain b>=(100a)^12. Together with the earlier absolute first-axis cutoff, the possible finite remainder has b<10^60 rather than b<10^120. This is not complete elimination of the remainder.
- **C:** 26 exact small-owner offset certificates and exponent constant inequalities; no finite rank extrapolation.
- **O:** Independent audit of all inherited geometry, complete residual elimination, Lean and official acceptance.

[Proof and effective bounds](2026-12-16/distributed-integer-transport-and-smaller-finite-box/PROOF.md).


### RECT-H3: inclusive upper boundary and smaller finite box (2026-12-16 JST)

- **M:** For c=(a−1)(b−1) the generic rank is c+1, by simultaneous actual pair-tangent spans modulo the radials. Official H3 stays strict; this addresses the inclusive user statement.
- **M:** For every a≥10,000, all strict admissible b,c are covered. The explicit proof retains old-incidence overlap, uses variable paired tests and two-node saturation, and gives four-class near-diagonal transport in its stated range. Independently audited; no asymptotic threshold substituted.
- **M:** The full actual multibatch quotient and upper-edge transfer cover 250(E−b)≤19b with no width gate. Other high-strip proofs cover c≥(a−2)b+1 at b≥4a² and two return-offset plateaus as recorded in the bundle.
- **C:** Exact-integer catalogue membership replay, not a tangent rank test. The sieve computes the complement of its explicitly stated proof union, not of every archival paragraph.
- **O:** In the inclusive statement the only remaining possible exceptions are strict, 5≤a<10,000 and a≤b<(100a)^12<10^72, after excluding the stated union and other prior results. Middle-ratio and small-axis closure not claimed; no Lean or official acceptance.

[Integrated proof, exact gates, dependencies and replay](2026-12-16/inclusive-boundary-and-narrower-box/PROOF.md).


### RECT-H3: finite-gate interior switches and wider G70 band (2026-12-16 JST)

- **M (sufficient):** Primal packet switching for q=2 through a−3 under explicit finite gates. Exact mixed-label incidence and rank at generic fixed quotient maps; the corrected half-power satellite scale is required to preserve leading full-target pivots. The middle ratios are not wholly closed.
- **M:** G70+ proves the long-third interval 1≤c−L≤b/20 if b≥256a(a+128), a≥5. Exact three-/four-block residue transport and five-owner path exchanges feed the actual simultaneous tangent construction. The remaining width gate is not removed.
- **M+C:** Original normalized q=1 cubic-root rank formula; no new augmented diagnostic. The exact modular replay checks 429 cases only. It does not replace the general proof or imply unrestricted H3.

[Proofs, exact conditions and replay](2026-12-16/interior-switches-and-wide-diagonal/PROOF.md).


### RECT-H3: G73/G74 boundary repair and million-first-axis cutoff (2026-12-16 JST)

- **M (G73):** For strict long-third a>=200000, t=c-(a+b-2)>=100 and b>=1000(a+t), actual full tangent rank. New exact circular 2x2 boundary exchanges make all positive packets >=floor(m/160); weighted class counts improved to m/40. Keeps SECTOR's genuine rank proof and provisional placement, replacing its degree-dependent lower-bound transport. Small gap t<100 uses prior sector under prior conditions.
- **M (G74, relative to pinned genuine geometric inequalities):** Every strict a>=10^6, arbitrary b,c has full critical rank and integer witness. Reworks effective first-axis proof with finer low/intermediate graph-test and old-coefficient regimes, high ratio Q>a/50, and G73 in near-diagonal gap branches. Together with G72, remaining possible finite exceptions have a<10^6 and b<10^48 (small a<=8 retain old outer bound). Neither full proof nor independent complete geometry audit claimed.
- **C:** 2000 deterministic small integer circular-partition checks for boundary repair, no tangent rank computation or finite extrapolation.
- **O:** Unrestricted H3, residual finite box, independent geometry audit, Lean and official acceptance.

[Proof and finite gates](2026-12-16/boundary-repair-and-million-first-axis/PROOF.md).


### RECT-H3: G75 four-class boundary repair and integrated smaller box (2026-12-16 JST)

- **M:** Combining the concurrent four-class construction with G73 exact repairs gives strict long-third H3 for a>=3000, t>=100, b>=500(a+t), via the same genuine packet theorem. No new geometric assumption.
- **Integrated bound, relative to archived papers:** The concurrent a>=10000 theorem is stronger than G74 and retained. Together with G72 (b>=(100a)^6 at a>=9), the original outer theorem at a<=8 and the concurrent upper-ratio and inclusive boundary closures, possible exceptions are strict with 5<=a<10000, b<10^36, c>L, 250(E-b)>19b. Other existing sufficient predicates further remove cases. This is an outer bound, not a full residual audit or proof.
- **O:** Complete middle-ratio and small-axis remainder, full independent geometric audit, Lean and acceptance.

[Proof and integration](2026-12-16/boundary-repair-and-million-first-axis/FOUR_CLASS_INTEGRATION.md).


### RECT-H3: a≥1,000, width-free upper strip, wider diagonal, and small-axis bases (2026-12-16 JST)

- **M:** Every strict format with a≥1000 is proved, from the whole-plane symmetric Hessian test, genuine selected-label incidence, explicit nodal bounds, and finite crossing-edge Hall. Replaces the 10000 threshold. Possible exceptions are under a<1000 and b<(100a)^12<10^60 before subtracting other gates.
- **M:** b≥(a−1)(E−L) is proved with no width restriction; in particular c≥(a−2)b. The two exact upper offsets use simultaneous actual returns. Shared-spine and two-free-offset theorems cover (E−b)/b≤1/3 at every a≥5 and (E−b)/b≤1/2 at a≥11, without a width gate.
- **M:** Diagonal band 1≤c−L≤b/5 at b≥40000a, a≥5. Linear gate and four-recipient extension have genuine row lifts and exact integer corrections, including five owners.
- **M+C:** Complete inclusive windows a=5,b≤27 and a=6,b≤20. The pinned old gates cover the other formats in these windows; all 303 not matched by those gates have exact modular witnesses, plus a raw actual-tangent check on one example. No extrapolation.
- **O:** All strict residual formats outside proved unions. No unrestricted proof or formal acceptance claimed.

[Proofs, exact small-axes replay and checksums](2026-12-16/small-axis-and-width-free-reductions/PROOF.md).


### RECT-H3: b<500,000,000 remainder and two wider strips (2026-12-16 JST)

- **M:** Absolute outer width b≥500,000,000 for each 5≤a<1000 in the strict long-third branch, by the genuine compressed nodal near-collapse count and old-code growth. Combined with previous results, every possible exception now has b<500,000,000, not b<10^60.
- **M:** Folded full tangent quotient with mandatory crosses proves a≥26, b≥a², Q≤a/4. In particular c≥3L in that range. No assumptions of independent full tangent planes or canonical-layer sign.
- **M:** One genuine mixed evaluation per source gives b≥200a and b/5≤c−L≤b/2−10a−80; joins with the prior diagonal band at b≥40000a. Actual simultaneous quotient ranks, not just scalar transport.
- **M+C:** The complete inclusive windows a=5,b≤34 and a=6,b≤23 now have exact rank or prior-proof coverage; 615 replayed cases not matched by the frozen earlier sieve. Four named integer-seam witness replays are supplied separately.
- **O:** Remaining finite strict formats outside proved strips; no global completion, finite-box exhaustion, or official acceptance asserted.

[Integrated proof, independent inputs and exact replay](2026-12-16/half-billion-and-middle-strips/PROOF.md).


### RECT-H3: width-free high ratio through 2E≤3b (2026-12-16 JST)

- **M+C:** Every strict format with 2E≤3b is covered, with no width cutoff. The support-fibre dimension strengthens Schubert incidence for the small first axes; the movable companion removes the last scalar seam b=2(E−b). The larger-axis shared-spine input is unchanged.
- **C:** Seven named remaining scalar cases verified by exact genuine-pair Gale ranks. The exact scalar replay and finite rank certificates are distinct; neither is extrapolated.
- **O:** Residual long-third cases with 2E>3b outside earlier gates and the explicit b<500,000,000, a<1000 outer box. Full H3 and formal acceptance not claimed.

[Proof, exact scalar replay and seven actual ranks](2026-12-16/half-anchor-width-free/PROOF.md).


### RECT-H3: absolute linear outer width (2026-12-16 JST)

- **M:** b≥40,000a now guarantees the full actual critical tangent rank throughout strict H3. At a nearly collapsed nodal factor, a determinantal incidence supplies several genuine first-arm equations per label; the complementary score region is treated by effective old-code growth.
- **M:** Together with the pinned a≥1,000 result and the inclusive boundary, possible residual triples have 5≤a≤999 and b<40,000a≤39,960,000, after removing the already proved high-third, short-third, diagonal, and other strips. The earlier half-billion envelope is superseded.
- **O:** Complete exclusion of the finite remainder and formal acceptance remain open.

[Proof and independent review](2026-12-16/linear-outer-width/PROOF.md).


### RECT-H3: E≤2b for small and large first axes, and adjacent integer seams (2026-12-16 JST)

- **M+C:** E≤2b holds at every width for a=5,6 and at b≥350 for a≥7, by genuine common-core products and charged moving annihilator. The exact small-axis scalar sieve has no survivors. In addition the entire a=6,E=2b+1 layer is covered by the direct six-owner proof and earlier small windows.
- **M:** Integer-centred actual switches cover every stated c=qb ray at explicit width, q=2..a−3. In particular a=6,b≥4320,c≥2b is fully covered by the two adjacent E layers and q=2. Lower-flank c<2b actual transport closes the displayed near-seam band b≥10000a.
- **M:** Repeated eigenslot proves b≥200a, 9b/20≤c−L≤b−15a−240. This is a new exact interior strip, not a complete middle-region claim.
- **M+C:** Inclusive small windows a=5,b≤40 and a=6,b≤30 are fully covered: 1,144 actual modular tangent witnesses on the triples left by the frozen earlier catalogue, including prior proofs. No extrapolation from rank experiments.
- **O:** All remaining candidates lie in the earlier finite outer box and outside these additional regions. The small-width upper strip when a≥7, and the uncovered strict middle and integer seams, are not asserted closed by this entry. No unrestricted proof or formal acceptance claimed.

[Integrated proofs, exact seam replays and explicitly stated remaining gates](2026-12-16/core-seam-and-repeated-eigenslot/PROOF.md).


### RECT-H3: no width restriction at E≤2b; full outer widths for five and six rows (2026-12-16 JST)

- **M+C:** The entire E≤2b strip is covered, without a width cutoff. The prior small-axis and inclusive results are combined with the width-free shared-core proof and exact actual Gale chains for 349 maximal critical c (covering 921 triples). Independent full replay matched the rank log.
- **M:** Low diagonal through b/5 for a=5,6,b≥2600, by exact centered transport and genuine mixed slots. Together with the proven neighboring bands and exact E=2b+1 seam, **all c** are covered at a=5,b≥2600 and at a=6,b≥60000.
- **O:** Remaining strict formats require E>2b and are outside these and other proved regions. For a=5 only 41≤b<2600 and for a=6 only 31≤b<60000 are left before other certified gates. No unrestricted H3 or formal acceptance claimed.

[Proof, exact replay and dependencies](2026-12-16/full-second-width-and-small-axis-closure/PROOF.md).


### RECT-H3: all five rows, third-width Gale, and the high-axis width seam (2026-12-16 JST)

- **M+C:** All admissible third axes and widths with a=5. In the last window, exact geometry gates reduce 1,688,300 triples to 32, then 29 maximal-c actual witnesses suffice. All 29 passed independent exact replay.
- **M+C:** E≤3b at a≥9,b≥65 and a=8,b≥78. Genuine quotient realization and full-support movement give the former; the latter uses the six-plane differential and its auxiliary exact ranks. Finite scalar gate selection is not a sampled ambient-rank argument.
- **M:** All c at a≥130,b≥a², via exact small gaps, two mixed strips and the uniform penalized old-code bound; inherited M+C branches are labeled in the partition.
- **O:** The remaining strict formats have 6≤a≤999, c>L, E>2b, b<40000a, b<a² if a≥130 and E>3b in the new third-width regions. This implies b<5,160,000 globally; these are enclosing restrictions, not a declaration that every format inside remains open.

[Proofs, certified ranks and dependency map](2026-12-16/five-rows-and-third-width/PROOF.md).


### RECT-H3: all six-row admissible formats (2026-12-16 JST)

- **M+C:** Generic rank equals the expected critical rank at a=6 for every admissible b,c, with the bounded integer-grid witness. The separate old upper-boundary theorem includes c=5(b−1).
- **M:** The previously uncovered lower flank c<2b at b≥2600 uses genuine repeated/mixed slots and simultaneous completion, without a further upper width restriction.
- **C with proved gates and exact rank:** The finite upper flank has no gate misses among 21,445 candidates. The narrow-width lower flank has 100 residuals above the inherited small window, split as 45 low and 55 high gaps. The Hamiltonian cluster rule and exact normalized ranks verify all; two final single-format joint matrices have ranks 1929 and 2249 modulo 1009. Independent replays and exact list reconciliation pass.
- **O:** Remaining strict candidates now require a≥7, and remain subject to the previous third-width, high-axis and outer-width restrictions. The unrestricted non-contained Gale problem and official formal acceptance are not claimed.

[Six-row proof, gate replay and joint certificates](2026-12-16/six-row-closure/PROOF.md).


### RECT-H3: all seven and eight rows; width enclosure below 99,900 (2026-12-16 JST)

- **M+C:** Every admissible b,c at a=7,8. Analytic widths use exact discrepancy and genuine mixed/repeated completion. The last finite gates leave 36 seven-row formats, now certified exactly. The smaller-width certificate run gives 9,054 maximal third axes covering 11,410 strict triples without changing the critical rank. Adjacent upper equality remains a separate inherited proof.
- **M+C:** Every admissible c for b≥1000a at 7≤a≤24, b≥400a at 25≤a≤99, and b≥100a at a≥100. First-third and outer gap results meet at t=b/3. The outer proof uses uniform averaged products of coefficient codes and 5,709 exact interval margins, not finite geometric extrapolation.
- **O:** Any remaining strict example has 9≤a≤999, c>L, b<99,900 and is outside the earlier proved regions; the width cutoffs by first axis give sharper necessary restrictions. H3 overall and unrestricted Gale exclusion are not asserted complete.

[Seven- and eight-row closure, linear width theorems and verified replay](2026-12-16/seven-eight-closure/PROOF.md).


### RECT-H3: universal first gap and width-free E≤3b (2026-12-16 JST)

- **M+C:** c=L+1 at every admissible a,b, with no width or parity gate. The full-pivot overflow construction retains actual ordinary dependencies, including with no available slack; three final joint matrices have exact ranks 40, 91, 98.
- **M+C:** E≤3b now has no width cutoff. Marked genuine quotient dominance and exact incidence gates close the small-width gap; 2,282 exact maximal-third-axis witnesses cover the remaining 5,863 triples by projection at fixed critical rank.
- **M+C:** 9≤a≤24,b≥600,1≤c−L≤3b/4 by the genuine deficient-core completion and 576 exact scalar profiles; at a=9,10 the interval extends down to b=65 including three verified exact witnesses.
- **O:** A remaining strict case has 9≤a≤999, b<99,900, c≥L+2 and E≥3b+1, and must miss the other established regions. General H3 and official acceptance are not claimed.

[Proof, exact rank certificates and independently checked coverage](2026-12-16/first-gap-and-widthfree-third/PROOF.md).


### RECT-H3: second gap and exact internal-donor packing limits (2026-12-16 JST)

- **M+C:** c=L+2 holds for every admissible a,b. The large-axis proof uses genuine ladder limits and transport; exact scalar replay covers 1,000,450 pairs and the final actual joint matrix has rank 61/61.
- **M:** Exact fixed-weight label packing via integer profiles, with closed-form and divisibility-chain gates. Two exact internal-donor plans demonstrate failure of the older cyclic completion on the same inputs, without claiming novelty relative to other H3 proofs.
- **M:** The block loss identity imposes primitive perfect-budget restrictions. An admissible infinite family cannot be covered by this internal-donor sufficient architecture even with optimal packing. This is not a tensor-rank counterexample.
- **O:** Remaining strict candidates have c≥L+3, E≥3b+1, 9≤a≤999 and b<99,900, before the other proved gates. Unrestricted H3 and formal acceptance are not asserted.

[Proof, scope and exact replays](2026-12-16/second-gap-and-donor-packing-limits/PROOF.md).


### RECT-H3: all nine and ten rows, and core fans through 24 (2026-12-16 JST)

- **M+C:** All admissible b,c at a=9 and a=10. At larger b the last upper flanks are excluded by genuine moving records; the ten-row fresh-radial projection is injective on the relevant sum and reconstructs S from all original marks. The finite narrow branch uses 1,127 exact maximal-c witnesses after separate arithmetic and genuine geometry gates.
- **M+C:** All c throughout 9≤a≤24 and b≥600. The upper flank uses determinant-one core fans with 76 fixed auxiliary derivative ranks; the actual quotient lift and moving incidence give the unbounded mathematical conclusion. Exact lower intervals meet with no integer gap.
- **O:** Remaining strict formats require 11≤a≤999, E>3b, c≥L+3, b<99,900 and, at 11≤a≤24, b<600. These are enclosing restrictions, not an exhaustive list of open cases. Full H3 and formal acceptance are not claimed.

[Proof, exact certificates and scope](2026-12-16/nine-ten-and-core-fans/PROOF.md).


### RECT-H3: a≥142, universal third gap, and a narrower residual enclosure (2026-12-16 JST)

- **M+C:** Every strict format at a≥142 without aspect, width, obstruction-rank or slack gates. Balanced genuine quotient graph blocks, compressed Hessian incidences and the tightened cubic fallback give the proof. The exact replay covers 646 rational boxes; it is not ambient rank sampling.
- **M+C:** Every c=L+3. Genuine overflowing packet rules and residue-tree transport prove the analytic widths; the finite branch has 70,150 inputs and eight final actual joint rank certificates. Independent checks reproduce both logs.
- **O:** Remaining candidates have 11≤a≤141 and b<39,600, with b<600 at 11≤a≤24, b<400a at 25≤a≤99 and b<100a at 100≤a≤141. In all cases E≥3b+1, c≥L+4 and previously certified gates must be excluded. General H3 and formal acceptance are not asserted.

[Proofs, rational replay and exact certificates](2026-12-16/balanced-hessian-and-third-gap/PROOF.md).


### RECT-H3: a=11, a≥100, and the fourth gap (2026-12-16 JST)

- **M+C:** All a=11. The upper flank follows from a width-free genuine eight-row core with 18 fixed differential tests. The bounded part uses independently checked scalar gates, seven actual ladder assignments, and 912 exact maximal-third-axis ranks.
- **M+C:** All a≥100. The one-private-donor proof and 792 exact rational interval comparisons close 100≤a≤141; this is a general incidence argument, not sampled tensor ranks.
- **M+C:** All c=L+4. The redistributed owner word and exact modular transport of adjacent classes prove the unbounded region; four final exact joint matrices certify the finite exceptions.
- **O:** Residual strict candidates have 12≤a≤99, E>3b and c≥L+5, with b<600 for a≤24 and b<400a for a≥25. Earlier sufficient gates remove further cases. No unrestricted H3 or formal acceptance is claimed.

[Proofs and exact replays](2026-12-16/eleven-hundred-and-fourth-gap/PROOF.md).


### RECT-H3: a=12, a≥65, and the complete b≥65 seam through a=24 (2026-12-16 JST)

- **M+C:** Every strict a≥65, by low-rank pivots, actual compressed Hessian/contact tests and transport; 695 exact rational boxes check analytic inequalities rather than ambient ranks.
- **M+C:** Every a=12, with a genuine four-slot shared-variable lift, complete lower-side routing and 1,110 exact maximal-c witnesses. The paired regression (12,14,40) has full actual rank even though the fixed-orientation donor-packing architecture fails in every orientation.
- **M+C:** All c for 12≤a≤24,b≥65. The genuine marked atlas and core fans provide the upper flank; on the lower side the split ladder and shifted REP were applied to 2,350,790 exact triples, with no ambient rank sweep.
- **O:** Residual strict candidates satisfy 13≤a≤64, E>3b, c≥L+5, and b<65 at a≤24 or b<400a at a≥25. Thus b<25,600; these are coarse bounds before further gates. No general H3 or formal acceptance asserted.

[Proofs, scope and exact replays](2026-12-16/twelve-sixtyfive-and-seam-atlas/PROOF.md).


### RECT-H3: a≥48 and width-free Hall windows (2026-12-16 JST)

- **M+C:** Every strict format at a≥48 via actual mixed selections and strengthened exterior proofs. The 1,439 exact rational boxes validate analytic inequalities rather than sampled tensor ranks.
- **M+C:** At a≥25, every positive t=c−L up to b/3 or with t²+(a+3)t≤2(a−7)L, including t²≤ab. Gaps up to four are inherited; the new geometry is genuine split and anchored Hall transport, with a separate exact scalar complement at b<4a.
- **M+C:** For 25≤a≤47 and b<4a all lower gaps through c=2L−6. The new finite complement contains 28,335 exact centered packet plans after canonical filtering. Opposing slots give actual tangent rank without an ambient finite-field rank sweep.
- **O:** Residual strict candidates lie at 13≤a≤47, E>3b and c≥L+5, with b<65 at a≤24 or b<400a at a≥25. At a≥25 both low-gap tests must fail; if b<4a only c≥2L−5 remains. No H3-wide or formal acceptance asserted.

[Proofs, bounds and exact replays](2026-12-16/fortyeight-and-hall-windows/PROOF.md).


### RECT-H3: every first axis a≥25 (2026-12-16 JST)

- **M+C:** Complete strict H3 for a≥25, with no width, ratio, third-axis, support or slack condition. At 25≤a≤47 the two width ranges split at b=4a, then at t=b (braid/projective) or c=2L−5 (centered/narrow upper). The earlier all-a≥48 result covers the rest.
- **M+C, replay types distinguished:** Genuine braided slot placements and projective quotient dominance use exact interval inequalities. The narrow upper branch verifies 1,699,694 intervals with E>3b; the final 47 marked records use 117 exact auxiliary differential matrices, not a sampled full tensor rank.
- **O:** Remaining strict candidates before the separate small-width packet have 13≤a≤24, b<65, c≥L+5 and E>3b. No formal acceptance asserted.

[All a≥25, exact scope and replays](2026-12-16/all-first-axes-from-25/PROOF.md).


### RECT-H3 COMPLETE: every admissible integer triple (2026-12-16 JST)

- **M+C:** The complete rectangular H3 proof is assembled, for every strict 4≤a≤b<c<(a−1)(b−1). The final a=13..24,b≤64 lower side is exhaustive: 26,430 exact formats, no leftover, ending with 31 genuine checked packet constructions. The upper side uses 103,368 formats after E>3b, covered by exact arithmetic and checked auxiliary joint-record matrices, with independently replayed logs. Every earlier dimension range is linked to its fixed proof in the final partition.
- **M:** The separate inclusive equality c=(a−1)(b−1) is proved by actual pair tangents and is included in the final theorem. Literal-minor interpolation gives exactly the bounded H3 grid witness; dominance and cone dimension give the expected generic complex rank.
- **O (formalization only):** No dimensional residue in this integrated mathematical proof. Lean formalization, official checker, submission and acceptance have not been asserted. This proves rectangular H3, not independent other branches of Friedland's conjecture.

[Complete proof, frozen dependencies, replays and hashes](2026-12-16/complete-rectangular-h3/PROOF.md).


### RECT-H3: unified manuscript for the complete proof

The [article PDF](2026-12-16/paper/RECT-H3.pdf) and [editable LaTeX](2026-12-16/paper/RECT-H3.tex) organize the established proof at 406860f into a common literal tangent and grid interface, a strict coverage partition and a separate inclusive boundary. The fixed detailed logical inputs and all exact replays remain the electronic appendices. A four-row unpaired endpoint note clarifies an empty-bin convention; no new dimension, formal acceptance or submitted Lean claim.


### RECT-H3: first verified Lean modules from the unified article

- **Lean checked:** [source and replay notes](2026-12-16/paper/Lean/README.ja.md), with [kernel output](2026-12-16/paper/Lean/LEAN-VERIFY.log). Six modules compile on Lean v4.33.1 and pinned Mathlib. They cover the strict partition, quotient interface, ceiling/plateau equations, coordinate projection, ordinary transport budget, and the actual complex witness to exact bounded-grid bridge.
- **Precise limit:** official_of_paper_inputs is a checked implication from the geometric region inputs; it is not an unconditional Lean proof. No sorryAx or custom axiom is used. The formalization of those genuine geometric proofs and certificate lifts remains outstanding. The mathematical article and its pinned proof graph are unchanged.


### RECT-H3: single-volume manuscript and memory-aware Lean bridge

- The PDF delivered separately contains the six-page article, the component proof texts, internal bookmarks, and an embedded offline source/certificate archive. [Build source and PDF validation](2026-12-16/paper/Standalone/README.ja.md) give the fixed source commit and the file digest. This assembly does not replace an independent mathematical audit or rerun every archived certificate.
- [Lean low-memory implementation](2026-12-16/paper/LeanLowMemory/README.ja.md): formal projection-plus-kernel lift for genuine tangent matrices, finite-modulus to characteristic-zero bridge without evaluating an ambient determinant, and direct bounded-grid representatives when the modulus is small enough. The small smoke case uses a symbolic single-coordinate reduction instead of evaluating the whole product. All eleven modules checked serially; observed per-process peak RSS 3074.3 MiB. Full region geometry, concrete certificate integration and unconditional formal H3 are not claimed.


### RECT-H3 Lean wave 2: unconditional branches and exact remaining target

- **Verified official grid form on these ranges:** upper equality; every strict format with deficit E≤L+1, including a=b; the entire c=L diagonal with either first axis even; all short four-row formats; the equal-count slice budget condition; all 59 strict formats with b≤6. The last atlas uses 38 sparse GF(2) witnesses and 21 rank-preserving projections. The auxiliary code regenerates literal inputs and validates their hashes; Lean, not the generator, proves every packed identity.
- **Checked foundations:** common-parameter contact/quotient tests and dimension loss, actual tensor-arm transport and nested limits, checked donor projection slots, critical-rank endpoints, and short-width jump analysis. Core sequential replay: 46 modules, 103 reported axiom audits, peak per-process 3071.4 MiB; added proofs have their own logs. See [source and reproduction](2026-12-16/paper/LeanWave2/README.ja.md).
- **Remaining:** `RectangularH3.exact_iff_needsNodalH3` identifies the formal residual; the implication from that residual is not an unconditional `H3Exact`. The short odd-diagonal argument is paper-only. No official submission or acceptance is claimed.


### RECT-H3 Lean wave 3: complete diagonal and additional true tangent witnesses

- **Verified unconditional grid theorems in Lean:** entire diagonal (c=L) including all odd/odd formats (actual two-row stabilization); all 135 strict formats with b≤7 and all 57 with b=8,a=4,5,6 (133 new); an analytic part of E=L+2 when a+b is even, b≥a+4, b≠3a−2. See [precise theorem list and logs](2026-12-16/paper/LeanWave3/README.ja.md).
- **Checked foundations for the residual:** explicit rank-two moment tests, compact normalized minor cone, simultaneous polynomial gates with enough actual pair labels; nested packet limits, genuine divided differences and receiver layout-to-grid theorem with no geometric rank premise; balanced and forbidden-part multigraph pairings for the short-axis lift. The primary receiver gate now needs only seven cyclic natural-number inequalities; two concrete non-divisibility cases are kernel-checked. General placements and higher incident configurations remain.
- [Exact verified residual equivalence](2026-12-16/paper/LeanWave3/ResidualPencils.lean) removes the new branches. It is not a completed unconditional `H3Exact`. Numerical certificates are reconstructed deterministically, digests checked, and verified by the Lean kernel, not assumed from Python. No official acceptance.


### RECT-H3 Lean wave 4: all even second-layer widths, complete b≤8 and simpler selectors

- The Lean kernel proves the full E=L+2 layer when a+b is even, with no aspect or square exclusion. Also checked: all b≤8 (265 strict formats plus 15 upper equalities) and 1,639 of 1,644 divisible-R lower-box formats using layered packets. The five atlas exclusions are explicit in [the exact theorem list](2026-12-16/paper/LeanWave4/THEOREMS.json). The count is restricted to a∣R and is not the count for the full lower box.
- Short-axis relative ranks now select the first width by one ceiling division without scanning the width cap; this is a checked seed reduction, not a global width lift. A complete local easy G59 row and reserved-edge quota construction are checked. Uniform simultaneous gluing and the hard repair remain. The balanced cyclic packet gate accepts an eight-word sufficient check without a full row loop. Independent witness generation hashes are checked, and actual right inverse identities are kernel-verified.
- [Source, exact logs and replay instructions](2026-12-16/paper/LeanWave4/README.ja.md). The exact remainder is `exact_iff_needsWaveFourFinal`. Its right-hand side is not proved. No claim of an unconditional full formalization or official acceptance.


### RECT-H3 Lean wave 5: unequal pencils, true easy width lift, and exact lower transport

- **M / Lean:** an unequal-width pencil selector needs no divisibility of the excess; the short-third-axis easy width+2 step now glues the literal quotient and old core on one parameter list. Odd second-normal slack is proved at a≥5 and the positive paired shortfall is isolated. The fixed-conormal splitting and repeated cuts are formalized, without claiming moving-record dominance.
- **M+C / Lean:** all 1,644 a-divisible strict formats in the stated lower box; a general +2/+3 arithmetic-certificate upgrade for unequal counts; 66 strict b=9 cases with a=4,5,6 and four further 7×9 top cases. For identical factors at 6×9×33, plain quotient certificate peak RSS 1,555,820 vs 1,946,968 KiB and elapsed 27.161 vs 32.773s; the tiny case is not a performance gain.
- **O:** the unproved universal residual is precisely checkpointed by `exact_iff_needsWaveFive`; no full formalization or official acceptance. [Sources, exact scope and replay](2026-12-16/paper/LeanWave5/README.ja.md).


### RECT-H3 Lean: submission dependency core and verified frontiers

- **M / Lean.** The new straight-line entry preserves Wave 5's residual pointwise before adding coverage. An elementary inclusion removes the older uniform pencil gate and the primary gate; obsolete checks are kept outside the entry. At equal scope, the audited local import closure falls from 359 to 347 modules. The three explicit outstanding inputs are short-axis, four near-diagonal gaps, and long-axis residual; `exact_iff_routes` proves the equivalence, not those inputs.
- **C / Lean.** All (7,9,c) strict formats and (8,9,c), 10≤c≤20, add 45 strict formats. A 16-module selected clean replay checked the actual 4×9×13 quotient certificate. The enlarged current entry has 379 local modules; all 203 generated source hashes and import headers pass. The a=13 packet shard gives 1,417 verified keys of 2,054 in that route, not a disjoint novelty count.
- **O.** The hard G59 mark/transfer results, the odd pivot-coordinate charts, fixed-contact quotients and G49A Fourier bins are checked continuations but not included in the named entry. The required hard lift, odd paired ranks, moving-contact and other long-axis residual work is not complete. No official submission or acceptance. [Submission core, minimal routes, replay and logs](2026-12-16/paper/LeanSubmissionCore/README.ja.md).


### RECT-H3 Lean wave 7: direct short-axis closure and width-nine atlas

- **M / Lean.** The direct first-tick rule plus new certified seeds closes every odd width for a=7,c=b+3, and the easy-budget part at a=8,c=b+3. The finite and short certificates and the exact residual split are checked as separate modules under the memory cap; the single large joined import was not used for verification.
- **C / Lean.** 53 further strict width-nine formats, 35 completing the a=8,b=9 slice and 18 at a=b=9,c=10..27. The finite entry's 60 reachable generated sources were independently regenerated with their exact hashes and import headers. This does not close the entire width-nine slice.
- **M / frontier.** Verified actual common rank of the high/low G59 quotient rows, giving donor kernel and recipient cokernel dimension one. Verified compatible-jet contact rank transfer, odd completed-coefficient chart/readout equality, and the full normalized local divided-difference rank without assuming a bin layout.
- **O.** Hard simultaneous nonzero transfer and actual lift, disjoint odd paired contact rank, moving incidence dimensions, and the geometric receiver realization of the local G49A rank remain. No official submission or acceptance. [Proof entry, closeout and replay](2026-12-16/paper/LeanWave7/README.ja.md).


### RECT-H3 Lean wave 8: closed odd second layer, symbolic lower band, and complete source preservation

- **M / Lean:** the disjoint Kneser transfer and the single formerly isolated case (6,11,43) now give all strict a≥5 with E=L+2, including odd a+b; the even branch was already established. The exceptional proof uses a checked factored finite-field right inverse, not the unfinished monolithic alternative.
- **M / Lean:** for every strict format with L≤c, c+3≤2L and a dividing R, the actual simultaneous quotient construction yields GridSpan. This removes the earlier 2b+2≤a+c bound and improves c+6≤2L to c+3≤2L. The 1,644 a-divisible lower atlas keys no longer require enumeration on this route. Also verified: 8 more strict (9,9,c) formats, c=28..35.
- **M / frontier:** hard G59 paired blocks in one tilt are nonzero together, with actual eta-column and signed transfer identities. The moving contact pivot factorization now yields compatible first-order sections when the chart identities hold. Actual short-axis global lift and moving-incidence cost are not closed; a=4 odd second layer and whole H3 remain open.
- [Wave 8 checked theorem sources and replay](2026-12-16/paper/LeanWave8/README.ja.md). The separately committed historical Lean source archive preserves exact versions, including drafts and packed generated source, and has an added late snapshot. No official submission or acceptance.


### RECT-H3 Lean wave 9: long-axis divisible ranks and completed width-nine atlas

- **M / Lean:** every strict format with (c\ge a+b-2) and (a\mid R) or (b\mid R) now has an actual `GridSpan` witness, without aspect-ratio restrictions. All strict (a=b=9) are verified (21 new values (c=36,\ldots,56)). For (a=4,E=L+2), the Lean proof leaves only the three pressure formats ((4,11,25),(4,25,66),(4,27,72)).
- **M / frontier:** the hard G59 graph-to-Jacobian lift and the single-low actual graph are verified. The many-low graph and its full critical-rank integration are not yet checked.
- **C:** the three pressure formats have independently replayed exact GF(5) factored matrix witnesses, not Lean-kernel certificates.
- **O:** `SubmissionWave9` is a checked residual equivalence, not the final unconditional H3 theorem. Long nondivisible and other residual branches remain; no official acceptance claimed. [Sources, replay and scope](2026-12-16/paper/LeanWave9/README.md).

- **Wave 9 checked addendum (M / Lean):** the many-low G59 graph and its lift to the actual Jacobian are now checked for the stated numerical gate and an explicit old witness, including 2≤ell, 2ell≤a, and 4≤k. This resolves the graph-construction subgoal recorded above, not the unrestricted critical-rank and seed integration. [Proof and replay](2026-12-16/paper/LeanWave9/Short/ManyLowChecked/README.md).


### RECT-H3 Lean wave 10: short-axis plateau lift and bounded seed reduction

- **M / Lean:** all critical short-axis width-two lift steps are checked for actual tangent spaces. The arbitrary short axis is reduced to its first critical seeds, with explicit width cap (a+1+2lceil a(a-2)^2/4
ceil). The new sharded GF(2) witness at (5,10,12) discharges all short-and-diagonal cases for first axis 5. Prior smaller-axis proofs are unchanged.
- **M / frontier:** exact four-owner critical rounding, cyclic counts, local capacity and the global weighted-graph slack identity; actual square one-waste local rank and residual-hyperplane transport; first-gap zero-ordinary coefficient chart on original fixed-pivot exterior factors; actual first-order moving-contact lift under bordered tangent equations. Global near/long geometric coverage is not implied. The critical one-slice corner route provably cannot cover new long-axis residuals.
- **M / certificate infrastructure:** factored GF(5) tangent solver and packed product soundness are kernel verified. This alone is not a proof of the three individual pressure formats; keep their exact external results and individual Lean verification separate.
- **O:** short seeds for larger first axes, near-diagonal and nondivisible long remainders still need integration. No official acceptance claimed. [Sources, scope and replay](2026-12-16/paper/LeanWave10/README.md).

- **Wave 10 checked addendum (M / Lean), First pressure format checked:** the complete factored GF(5) actual tangent witness (4,11,25), R=29, is kernel verified. For four rows and E=L+2 only (4,25,66) and (4,27,72) remain to be Lean-checked. The radial fields of both are separately checked, not a whole-grid proof. [Checked witness, narrowed dispatcher and replay](2026-12-16/paper/LeanWave10/GF5/FirstPressure/README.md).


### RECT-H3 Lean wave 11: actual first-gap routes and exact critical seed arithmetic

- **M / Lean frontier:** the full odd first-gap numerical gate now constructs the actual cyclic owner slots and legal two-donor label routing, with exact demand and waste. The quarter-deficit bound and its large-axis wide consequence are checked. Genuine geometric realization of all assigned receiver ranks is still required.
- **M / Lean frontier:** actual simultaneous overflow in the ambient two-stage transfer is checked for prescribed projected lifts. A separate repeated-color two-scale result supplies a common nonzero parameter choice from a full selected coefficient matrix; the auxiliary diagnostic is not counted. Moving pivots have verified polynomial clearing where the frames are invertible. No general near/long rank conclusion is inferred solely from these lemmas.
- **M / Lean arithmetic:** the exact largest short seed tick and the first strictly smaller plateau jump are checked, with an odd-axis family of cubic limiting-seed width. This sharpens enumeration and does not close the geometric seeds.
- **M / Lean routing:** the existing exact dispatcher leaves only b≥10. Its extended equivalence excludes the entire second-deficit layer only once that independently verified certificate is provided, and excludes the checked first axes through 5 on the short branch.
- Prior fixed certificates are unchanged; see checked addenda for end-to-end validations completing after this snapshot. Two distinct recovered historical 7×9×9 Lean sources are archived with their fixed original identities, outside the strict H3 proof. [Scope, files, and replay](2026-12-16/paper/LeanWave11/README.md).

- **Wave 11 checked addendum (M / Lean):** the actual GF(5) grid at (4,25,66) has been kernel-verified with split construction and all exact equations. The strict E=L+2 theorem now excludes only (4,27,72). The short-axis fixed seed (6,20,21), critical rank 56, is also verified end to end. The other a=6 seed is a separate pending proof. Verified actual overflow ownership and extraction supplement the previous chart under their explicit receiver hypotheses. [Checked continuation and replay](2026-12-16/paper/LeanWave11/VerifiedAddendum/README.md).

- **Wave 11 final checks (M / Lean):** both (4,25,66) and (4,27,72) are kernel-verified bounded-grid witnesses. The strict and inclusive results through the entire E≤L+2 band are checked in SecondCompleted; no second-layer exceptions remain. The two a=6 seeds are checked, and short_grid_first_le_six covers all strict c≤L for 4≤a≤6 without a width cap. The full H3 statement still needs short seeds above those axes and residual near/long geometry. [Final checks, exact source, and replay](2026-12-16/paper/LeanWave11/FinalChecks/README.md).


### RECT-H3 Lean wave 12: symbolic coupled slices and exact a=7 short remainder

- **M / Lean:** genuine sliced matching case 2 is verified through the bounded-grid conclusion (common raw-factor chart, actual divided tangent crosses, one simultaneous specialization). The integer gate allows all three slicing axes. Every strict deficit that is an exact multiple of L is discharged with no extra restriction; a strict short one below a multiple and the general integer margin are also checked. A two-parameter long family with the critical rank divisible by neither a nor b is verified. This does not assert arbitrary long-axis coverage or paper case 3.
- **M / Lean:** the entire strict short region for a≤7 except two a=7 parity tails is verified. Three additional GF(2) seeds and four symbolic sliced-matching seeds are checked. The remaining tails, odd b≥39 with c=b+1 and even b≥70 with c=b+2, reduce to the two specific perfect seed grids (7,39,40;130) and (7,70,72;240).
- **C and partial M:** both large a=7 GF(3) data sets have independent exact replay. Generic GF(3) soundness and the first seed's radial subsystem and two actual typed inverses of raw donor blocks are checked. Neither full fixed Lean GridSpan is claimed.
- **M / Lean frontier:** first-gap (4,10,13),(4,11,14),(4,12,15) are checked. The centered Cauchy row, two-donor common slot, and genuine variable filled/plain isolation now have proved local witnesses; no global near-gap or remaining long allocation is inferred without instantiating their tests.
- **O:** the full H3 theorem remains unclosed in Lean. [Verified scope and replay](2026-12-16/paper/LeanWave12/README.md).

### Rectangular H3, Lean Wave 13 (2026-12-16)

- **M/Lean:** zero-excess sliced matching with joint donor transport now reaches the literal integer-grid statement. The strict family `(4,3*n+2,6*n+5;8*n+5)`, `n≥4`, is checked end to end.
- **M/Lean:** four-row first gap for b divisible by three now reaches literal GridSpan for both parities without finite enumeration. Separate even and odd transport-budget identities do not imply realized tangent span.
- **C/Lean:** concrete seven-row GF(3) radial kernel checked for `(7,70,72;240)`; new packed donor/owner certificate shards for `(7,39,40;130)`. Raw products do not constitute whole-grid certificates.
- **O:** final GridSpan for both seven-row seeds, remaining near-gap residue classes, positive excess in the multi-neighbour proof, and the unconditional official H3 Lean theorem.

Sources, bounded replay and SHA256: [LeanWave13](https://github.com/miracleyacchi-lab/open-math-research/tree/main/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave13). Source capsules, including drafts kept separately: [Friedland Lean archive, Wave13](https://github.com/miracleyacchi-lab/open-math-research/tree/main/Friedland/LeanArchive/2026-12-16/Wave13).

### Rectangular H3, Lean Wave 14 (2026-12-16)

- **M/Lean:** `MixedFirstGap.a4_first_gap` gives the first gap (4,b,b+3) at the expected rank for all b≥4. Both outstanding residues modulo 3 are closed by genuine tangent constructions. No enumeration.
- **M/Lean:** `Wave14EightAfterTwo.exact_iff_latest` supplies prior routes and isolates two short a=7 seeds, seven remaining a=8 seed goals after the two checked witnesses, higher short-axis starts, and the remaining near and long cases. Finite candidate key bounds were proved for each fixed first axis. This is an equivalence, not an unconditional H3 proof.
- **C/Lean:** 2 of nine short-axis a=8 seeds now have literal grid witnesses in Lean; other GF(2) checks remain distinct. At each open seven-row seed checked subsystems expanded; both full GridSpan theorems are open.
- **M/Lean conditional:** the positive-excess budget gives literal GridSpan from the specific local receiver matrix witnesses, with simultaneous genuine perturbations and with exact lower-row/tilted-model linkage. The local combined rank witness stays open. The wide near-first integral pair routing is checked; earlier packet setup and its common geometric realization remain open.
- **O:** official all-parameter Lean statement and official acceptance.

[Lean Wave 14](https://github.com/miracleyacchi-lab/open-math-research/tree/main/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave14) and [source preservation](https://github.com/miracleyacchi-lab/open-math-research/tree/main/Friedland/LeanArchive/2026-12-16/Wave14) include exact check status, replay and SHA256.


### Rectangular H3, Lean Wave 15 (2026-12-16)

- **Alignment / independent kernel:** exact official H3 type, grid order and bound are unchanged. The paper's 13 fields and foundation branch's 20 fields are alternative sufficient proof bundles; their equivalence does not inhabit them.
- **M/Lean:** new genuine axis-graph and spare-label grid criteria. FORTYEIGHT rank for correlated cuts and true no-clipping plateau reduction checked. Shared projective frame at a fixed output verified; global moving-record dominance remains open.
- **C/Lean:** complete seeds (8,15,16;52) and (8,23,26;87), with checked same-parity extension; five short eight-row goals remain. Middle packet atlas covers 11,013 keys, including 16 of PACKETS31; unchecked generated keys are separate.
- **CI:** missing CLI parse fixed in the research foundations branch at 9445f2db0e73e816ea7a2013cda402fdcaac96ba. The scoped local replay is not an official GitHub Actions verdict or an official H3 checker pass.
- **O:** the full 13 inputs, the unconditional official theorem, and final official submission are not complete.

[Lean Wave 15](https://github.com/miracleyacchi-lab/open-math-research/tree/main/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave15) and [source preservation](https://github.com/miracleyacchi-lab/open-math-research/tree/main/Friedland/LeanArchive/2026-12-16/Wave15).

**Wave 15 final addendum.** The partial middle atlas now has 21,525 distinct selected lower keys with a verified literal GridSpan implication (numeric tally, not all lower triples). The new fractional-axis gate, the odd nine-row family, and the generic actual-owner bound are checked. The overall H3 theorem and official checker result remain open.


### Rectangular H3, Lean Wave 16 (2026-12-16)

- **M/Lean:** actual arbitrary-numerator rational-axis route and the coprime remainder-one pivot route (d,q≥3). New four-row twin family (4,b,b+4), 4∣b. Exact official residual integration updated without changing the target.
- **C/Lean:** a=8 short certificates (8,24,27;91) and (8,28,30;105), plus verified all-width gaps 3–6; three a=8 short seed obligations remain. A=9: seven new short seeds, all short formats through b=14. One additional actual donor/contact block for (7,39,40), not whole GridSpan.
- **C/Lean:** 25,911 of 26,430 prescribed lower-band keys in the exact named union by manifest tally. Its checked gates imply GridSpan; 519 keys outside these routes. No claim of all smallLower.
- **M/Lean conditional:** projective fixed-output product/gauge variation proof and high-axis mixed-exit contradiction with the precise input charts/code/rank assumptions. Global incidence and unconditional ranges remain open.
- **Submission:** pinned 512 KiB child-step preflight tests; no official checker pass, no PR. **O:** full PaperInputs and exact official H3 remain open.

[Lean Wave 16](https://github.com/miracleyacchi-lab/open-math-research/tree/main/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave16) and [certificate sources](https://github.com/miracleyacchi-lab/open-math-research/tree/main/Friedland/LeanArchive/2026-12-16/Wave16).

### Lean Wave 17

[Modular integration and audit logs](2026-12-16/paper/LeanWave17/Integration/REPLAY.md) and [checked scope and open obligations](2026-12-16/paper/LeanWave17/README.md). The exact-equivalent wide interface removes the all-width four-row initial strip and both new middle packet lists; the separate short interfaces add eight-row and nine-row literal witnesses. A residual equivalence is not a proof of its residual proposition. Prior checked artifacts are unchanged.

**Wave 17 addendum:** [late verified nine-row, split-packet and first-remainder proofs](2026-12-16/paper/LeanWave17/LateChecked/README.md); the strict H3 residual and official checker remain open.

### Lean Wave 18

[Verified scopes and replays](2026-12-16/paper/LeanWave18/README.md). The newest exact-equivalent residual interface is in Integration/Wave18Final.lean (see Wave18Narrow.lean for the separate margin filter). It uses one unclosed eight-row seed and the filtered infinite short-seed predicate and the trimmed ten-row list above first axis 12, with the named checked gates removed from the long and near obligations. The conditional geometric bridges do not themselves discharge the remaining original hypotheses. No official submission or checker pass.

### Lean Wave 19

[Checked increments and remaining conditions](2026-12-16/paper/LeanWave19/README.md). Adds verified literal widths 9×18×19 and 10×12×18 (the latter propagates to an unbounded even-width class); verifies reusable packed-check and upper exceptional-column construction tools. Preserve the fixed Wave18 exact residual theorem.

### Lean Wave 20

[Lean proofs and scope](2026-12-16/paper/LeanWave20/README.md). Replaces the numeric owner-section requirement in the stated seven-row terminal implication; extends the genuine nine-row first short gap. No global H3 completion.

Adds a checked q-window terminal at (13,13,30), eight actual clipped-split witnesses, the odd-width 11-row gap-eight class, and the short two-dimensional pencil family. First-order pencil results and finite atlas coverage are distinct from the general official H3 assertion.

The typed lower atlas remainder is 184, from the fixed old 200-key list. The small short seed lists are narrowed to 10/34/58/70 for axes 9–12, and the general three-axis pencil selector is integrated without changing the official target.

The checked terminal for (8,33,34) closes the entire short-third-axis branch at first axis 8. Integration/Wave20NoEight.lean is the latest exact equivalence; it does not prove the remaining branches.

### Lean Wave 21

[Checked evidence and residual scope](2026-12-16/paper/LeanWave21/README.md). Adds heterogeneous odd-axis grid spanning, its independently replayed all-odd long family, an exact arithmetic selector across axis orientations, and the seven-row terminal assuming only the 27 remaining weak owners and five donors. The complete arbitrary-format statement remains open.

The independently replayed integration adds the three-plane selector to all three large residuals while keeping the small component parametric. The source location is Integration/FanoResidual/PencilTriResidual21.lean in this wave.

Use the thirteen-key atlas (171 remaining) and combined four-row gap-five packet as the latest optional inputs. Their narrower predecessor packets in this wave remain preserved for reproducibility.

Latest exact wrapper: Integration/Wave21SmallRefined.lean. First-axis nine c=b+3 at all even widths and the width≤18 whole short band are derived from the last literal terminal in this wave. This is not an unconditional global theorem.

### Lean Wave 22

[Checked source, evidence, and limits](2026-12-16/paper/LeanWave22/README.md). Removes the fixed seven-head restriction, factors out expanded binary cases in the exact reduction, closes the whole strict first-axis-4 gap-five band, and reduces the exact middle-lower list from 171 to 150. Earlier proof files remain immutable.

[Final replay and exact combined reduction](2026-12-16/paper/LeanWave22/Addendum/README.md): `official_target_iff_combined22`, plus terminal literal witnesses `(9,25,27;103)` and `(12,12,15;59)`. These do not close every required branch.

### Lean Wave 23

[Checked source and exact scopes](2026-12-16/paper/LeanWave23/README.md). Integrates the three prior short literals; closes strict first-axis-4 gap six and even first-axis-10 gap four; adds the eight-head catalog, Fano powers, and 21 suffix-cropped middle-lower tangent proofs (150→129). The cyclic block witnesses distinguish exact arithmetic, mathematical implication and remaining Lean bridges. No previous content is replaced.

[Final terminal receipts](2026-12-16/paper/LeanWave23/TerminalAddendum/README.md): (9,25,28;105), (12,12,18;65), and their exact short-roster reductions. The earlier arithmetic checkpoints are preserved.

### Lean Wave 24

[Proof scopes and replay](2026-12-16/paper/LeanWave24/README.md). The symmetric (7,39,40) route now proves literal GridSpan and the odd-width gap-one band. A reusable cyclic multislot bridge checks simultaneous blocks. A8+ branches support the exact combined Fano/finite catalog; first-axis-4 and first-axis-10 residual clauses advance. Check final receipts for each individual terminal.

[Final global terminals](2026-12-16/paper/LeanWave24/Addendum/README.md): (7,70,72;240), (9,63,65;273), (9,85,88;374), and (10,29,35;141). All strict short first axes 4–7 and the specified odd-width bands are closed. The formal small/middle/large remainder is not empty.

[Late geometry checkpoints](2026-12-16/paper/LeanWave24/LateGeometry/README.md): five-residue gap-seven first-axis-4 family and genuine multicolour common-layout bridge. The 42 reflected gates do not yet change the 129-key remainder.

[Middle-lower typed closure](2026-12-16/paper/LeanWave24/MiddleClosure/README.md): all 42 new actual GridSpan proofs and the exact 129→87 remaining equivalence now compile. Previous staged arithmetic and geometric snapshots are retained.

### Lean Wave 25

[Verified scope and replay](2026-12-16/paper/LeanWave25/README.md). Adds all first-axis-11 gap-eight widths, three actual cyclic first-axis-nine witnesses, unbounded Skolem triple designs, and verified geometric chart extensions. Exact ambient and roster status is stated in the final receipts. No submission or official acceptance.

[Exact Wave 25 terminal supplement](2026-12-16/paper/LeanWave25/Addendum/README.md): 42 actual middle-lower GridSpan proofs, 87→45 equivalent named remainder, and short-roster and combinatorial scopes. This does not close the official H3 statement.

[Late checked certificates](2026-12-16/paper/LeanWave25/LateCertificates/README.md) close fifth-gap residue 5 and independently replay the middle 42 exact reduction.

[Middle carry, 45→19](2026-12-16/paper/LeanWave25/MiddleCarry/README.md): second exact terminal (26 additional real GridSpan cases). Together with the first 42 this is 68 newly checked on the named middle-lower route. The whole official H3 remains open.

[All large widths at first-axis four and gap seven](2026-12-16/paper/LeanWave25/FifthGapAllLarge/REPLAY.md): the last residue-four branch for b≥19 passed Lean and independent kernel replay. This separately extends the prior sufficient region.

### Lean Wave 26 initial carry

[Checked third-axis fan](2026-12-16/paper/LeanWave26/Initial/README.md) removes seven more exact cases, 19→12; the first-axis-four gap-seven route has only b=17,18 left.

### Lean Wave 26

[Wave 26 verified scope](2026-12-16/paper/LeanWave26/README.md): the strict first-axis-four gap-seven family and all 200 named middle-lower atlas cases are closed. This is not the entire middle region or H3. Actual first-axis-nine grid certificates, AOP gluing, universal Steiner and other geometric proof receipts remain separately scoped.

[Final Wave26 typed proof scope](2026-12-16/paper/LeanWave26/Addendum/README.md): complete PaperInputs.smallLower (26,430 triples; independent replay), both last first-axis-nine short witnesses, 48 additional first-axis-eleven witnesses (44 in exact 55→11 equivalence), and checked mixed-plane long-axis family. No official checker acceptance.

### Lean Wave 27 initial carry

[Checked roster and genuine multiple-owner tangent witnesses](2026-12-16/paper/LeanWave27/Initial/README.md). Exact first-axis-eleven short roster: 11→7 (55→7 composed). New four-row witnesses at `b%(m+2)=m` in the applicable critical parameter region dispense with the previous quotient and parity requirements; the other MultiOwner26 gates are recorded separately. No official acceptance.

### Lean Wave 27 checked results

[Formal scope and replay](2026-12-16/paper/LeanWave27/Results/README.md). Full strict short-third-axis conclusions for a=9 and a=11; 22 additional actual a=10 short seeds (exact 29→7). Four smallUpper34 packets plus the disjoint analytic top branch cover 23,740 formats and close the entire a=13..18 subregion; the complete a=13 projection of smallUpper35 covers 2,530. SmallLower is supplied by the new exact paper interface. The optimized mixed Steiner residual, unpadded Skolem witness, and four-row actual arc construction enlarge independent covered regions. Shared-cut evaluation results are constituent lemmas, not a global owner-rank result. No official acceptance.

[Wave 27 late checked supplement](2026-12-16/paper/LeanWave27/Late/README.md): checked Upper35.routed14–routed16, consumed by the already checked generic grid theorem; a=13..16 covers 14,097 Upper35 formats by this route. Directed-cover geometry remains open. No official acceptance.

### Lean Wave 28 opening checkpoint

[Scope and replay](2026-12-16/paper/LeanWave28/Initial/README.md): exact ten-row short reduction 29→6; Upper35.routed17 and routed18 consumed by the checked width-strip grid theorem. The cumulative strict formats of the full a=13..18 subregion of smallUpper35 are 25,333. Remaining higher axes and whole H3 are separate.

### Lean Wave 28 verified results

[Fixed scope and proof files](2026-12-16/paper/LeanWave28/Results/README.md). Narrow.smallUpper34 discharges the exact original field, independently kernel-replayed, all 25,726 formats. Three genuinely proved final endpoints use the same checked 27×27 arm leaf. Upper35 exact route certificates through a=23 (66,865 formats); first axis 24 still separate at this snapshot. Checked twelve-row residual 68→9, actual ten-row seed (25,29) and exact 29→5 residual, directed-head exact gate, and owner-field common-open proofs. No official acceptance.

### Lean Wave 28 middle-field completion

[Exact smallUpper35, compiled source inventory and replay](2026-12-16/paper/LeanWave28/MiddleClosure/README.md). Upper35.smallUpper35 matches the original paper interface without new premises. Together with lower and narrow-upper fields, all three pieces and 129,798 strict formats are Lean-certified. No official checker acceptance or all-parameter H3 claimed.

### Lean Wave 29 integration and short checks

[Checked sources, exact residual rosters and audit scopes](2026-12-16/paper/LeanWave29/Integration/README.md). MiddleFinal28 supplies the exact three fields, leaving ten explicit obligations. First-axis 10 short 29→3 and first-axis 12 short 68→5 are checked using actual GridSpan proofs. Large/ and Design/ carry their stated partial structural results only.

[Wave 29 terminal replay and true-motion erasure](2026-12-16/paper/LeanWave29/Terminal/README.md): official_iff_without_narrow_middle28 independently replayed against imports; verified structural deletion lemma for the actual projected Jacobian motions. The remaining H3 hypotheses are explicit.

DirectedZeroOne adds the checked q≡0 branch and official_target_iff_directed28 with its exact conditional target.

### Lean Wave 30 checked increments

[Exact scope and source packets](2026-12-16/paper/LeanWave30/Results/README.md):
actual short GridSpan (12,62,65;353), checked q≡2 strip/lift extension
and all-residue gate with explicit Ready29 boundary, true-motion
budget. No assertion of all-parameter H3 or official checker result.
Exact short cut 3+4. A genuine unbounded-width theorem is provided under
the precise WideFinal29 range and divisibility premises. Early atlas
row checks and long obstruction lemmas are recorded separately.

First-axis four has the checked exact reduction four_iff_paired and actual proofs outside Paired.

### Lean Wave 31 checked increments

[Sources and exact hypotheses](2026-12-16/paper/LeanWave31/Results/README.md):
short 2+4 with actual GridSpan (10,92,97;453), reversed third-axis
divisor theorem, conditional shifted widths and four-plane sharp
repair. Whole H3 and official acceptance remain separate.

[Wave 31 late results](2026-12-16/paper/LeanWave31/Late/README.md):
actual (12,69,70;389), (13,24,26;133) Lean witnesses, and explicit
small-deficit contact under its arithmetic conditions.

The exact 2+3 short remainder is checked in LeanWave31/Late/Short/TwelveExactThree. Compressed-pencil replay scope: LeanWave31/Late/Long-DoublePieces; not the terminal assembly.

Wave31 follow-up: `LeanWave31/VerifiedFollowup/EarlyAxis13` closes the a=13 early strip at b≤64; `SingleWord` checks two common-word lemmas, not the asymptotic result.

Wave31 terminal: `LeanWave31/LongGate/DoubleSelector31.lean`; 13/13 independent replays. Quotient eligibility still required.

### Lean Wave 32 verified increments

[Sources and exact scopes](2026-12-16/paper/LeanWave32/Results/README.md):
early registry through axis 24, actual conditional paired zero-test,
and two-obstruction factorization of the long-side quotient criterion.
Typed atlas-to-target theorem and independently replayed strict infinite gain are in Middle/EarlyOfficial and Long/StrictGain respectively.

[Wide arbitrary q and nonzero remainders](2026-12-16/paper/LeanWave32/Late/Wide/AllQ/README.md). Actual SpanAt under the stated arithmetic hypotheses, not a full wide-field discharge.

[Independent replay scopes](2026-12-16/paper/LeanWave32/Verification/README.md).

First-axis-four independent replays: LeanWave32/Terminal/Four/FourPairJetReplay32.
Latest directed-selector reduction: LeanWave32/Terminal/Long/ExactDirected/DoubleResidual31.lean.

Four-axis derivative recovery lemma: LeanWave32/Added/Four/FourPairDerivative32.
Actual single-word derivative identities: LeanWave32/Added/Large/word-derivative-lean.

Unified exact early reduction: LeanWave32/Wing/Middle/winggate31.

### Lean Wave 33 verified increments

[Sources, dependencies and scope](2026-12-16/paper/LeanWave33/Results/README.md).
Wide price/pure-arm construction, sheared q>a gate, genuine word-movement
inequality, paired conormal reduction, exact same-rank projection,
and the integrated 2+3 short residual. Official H3 remains open here.

[New strict infinite wide family and supporting checks](2026-12-16/paper/LeanWave33/Late/README.md).
Quarter-rate whole branch `wide_four`: LeanWave33/Late/Wide/frozen34-quarter with Results/Wide/frozen34-data.

[Checked sheared gain, exact modulo gate, and bidirectional prices](2026-12-16/paper/LeanWave33/Terminal/README.md).

[Separate H/G witnesses and reproducible price coverage accounting](2026-12-16/paper/LeanWave33/Added/README.md).

Modulo replay and pulse coefficient lemma: LeanWave33/Final.

Sheared exact target adapter: LeanWave33/Final/Long/ShearedTarget.

### Lean Wave 34 checked progress

[Third-axis denominator four, divisible prices, and short block checkpoint](2026-12-16/paper/LeanWave34/Results/README.md). The global H3 residual remains open.

[Sheared plateau separation, free reversal and paired replay](2026-12-16/paper/LeanWave34/Late/README.md).

[Exact economic target reduction](2026-12-16/paper/LeanWave34/Economic/README.md).

[Additional Wave 34 checks](2026-12-16/paper/LeanWave34/Final/README.md).

[Latest short certificate and four-axis chart checkpoint](2026-12-16/paper/LeanWave34/Checkpoint/README.md).

Unbounded half_third and combined third_through_four: LeanWave34/Checkpoint/Wide.

### Lean Wave 35 checked progress

[Actual first Paired endpoint and rounded strip geometry](2026-12-16/paper/LeanWave35/Results/README.md). The global H3 residual remains open.

[Unbounded third-axis rates, general odd Paired rays and independent replays](2026-12-16/paper/LeanWave35/Late/README.md).

All first axes: `denominator_le_four` at LeanWave35/Late/Wide/frozen35-all.

[Additional Wave35 checked geometry](2026-12-16/paper/LeanWave35/Terminal/README.md).

[Mixed-height global construction and additional checks](2026-12-16/paper/LeanWave35/Added/README.md).

### Lean Wave 36

[Exact short residue and mixed-height cases](2026-12-16/paper/LeanWave36/Results/README.md). Both long geometric obstructions and uncovered general residuals remain separate.

[Unbounded-q ribbon and exact mosaic gate](2026-12-16/paper/LeanWave36/Late/README.md).

[Exact collision certificates and actual maximal-word bounds](2026-12-16/paper/LeanWave36/Geometry/README.md).

[Wave36 current boundary: first two Paired layers, all-density families, executable residual](2026-12-16/paper/LeanWave36/Final/README.md).

All a=4 now closed in Lean: LeanWave36/Final/Four/FourPairClose36 and FourBridge36. Original H3 still retains strict a≥5.


### LeanWave39: short-third-axis closure, a=4..12

Actual witnesses at (12,120,124;703) and (12,139,141;811) both pass Lean. Combining separate checked modules ShortThroughNine39, ShortAxisPair39 and PairTwelve39 proves all strict cases with 4<=a<=12 and c<=L. All of H3 remains open in the formal development. See the LeanWave39/Short archive.


### LeanWave39: long-axis pencil region

[Exact hypotheses, Lean sources and verification logs](2026-12-16/paper/LeanWave39/LongPencil/README.md). At strict H3 dimensions, the pencil and balanced pencil theorems certify actual bounded-grid tangent witnesses on the stated regimes. The terminal compiled and separately replayed; the full H3 formalization and official checker remain open.


### LeanWave40: checked density-two witnesses and two-axis extension

[Proof scopes and archived packets](2026-12-16/paper/LeanWave40/README.md). Concrete chart entrances now give actual GridSpan for the stated density-two regions at first axes 6–13. The two-axis extension is checked from seed inputs. The three Middle batches certify 4,361 strict formats; the complete H3 formalization and official checker remain open.


### LeanWave41: early rectangle closure and additional exact witnesses

[Theorems, replay logs, and exact remaining scope](2026-12-17/LeanWave41/README.md). The 13–24 / b≤64 early strip c≤L+4 is now closed by a quantified GridSpan theorem. Two further small-axis families replay, and two Middle batches add 4,157 exact witnesses. Full H3 remains open in Lean.


### LeanWave42: uniform sixth-excess theorem

[Lean source and exact remaining scope](2026-12-17/LeanWave42/README.md). The literal grid target is proved on all strict axes with E≤L+6. An exact equivalence restricts the global Lean goal to E>L+6. Full H3 remains open in Lean.


### LeanWave43: exact residual reduction and density-two witnesses

[Lean sources, exact hypotheses, and verification logs](2026-12-17/LeanWave43/README.md). The exact residual reduction incorporates the bounded middle box, while actual grid witnesses close the unit layer at a=25 and the stated Fleet regimes. Full H3 remains open in Lean.


### LeanWave44: reproduction erratum and checked interpolation

[Correction, sources and verification logs](2026-12-17/LeanWave44/README.md). For Wave43 Unit25 use the corrected manifest here: two sources now match the actual imports; the checked theorem and compiler receipt are unchanged. This also archives Fleet restoration and checked interpolation components. Full H3 remains open in Lean.


### LeanWave45: width-free density-two regimes and new witnesses

[Lean sources, hypotheses and logs](2026-12-17/LeanWave45/README.md). Width-free density-two witnesses under the exact fee and offset/remainder conditions, 12 new strict formats in the middle ledger, and checked transfer components. Full H3 remains open in Lean.


### LeanWave46: additional middle-axis exact certificates

[Lean source, exact scoped count and logs](2026-12-17/LeanWave46/README.md). Adds 155 endpoint keys and 983 strict formats beyond the existing five batches and Wave45 certificates. Full H3 remains open in Lean.


### LeanWave47: checked first-axis 15 batch

[Lean sources and replay logs](2026-12-17/LeanWave47/README.md). Adds 1,229 checked endpoint keys and 4,270 strict first-axis 15 formats, disjoint from the archived middle batches. Full H3 remains open in Lean.


### LeanWave48: axis-26 unit layer and lightweight fee proof

[Lean sources and exact proof scopes](2026-12-17/LeanWave48/README.md). Strict a=26, E=2L+1 now has checked GridSpan for every admissible width; the previously certified 983 fee formats have a smaller proof graph. The separate odd-width manuscript and finite calculations are not Lean results. Full H3 remains open in Lean.


### LeanWave49: six-row geometric transfer closure

[Lean sources, exact scope and verification](2026-12-17/LeanWave49/README.md). The numerical six-row transport alternatives are realized by actual simultaneous tangent-space constructions and yield exact GridSpan on the stated unbounded bands. Full H3 remains open in Lean.


### PaperRoute50: paper-first formalization map

[Six workstreams mapped to all 13 exact Lean fields](2026-12-17/PaperRoute50/README.md). The fixed paper dependencies, the checked official upstream carveouts, and partial local witnesses are tracked separately. This mapping is not a new Lean proof or a claim of full H3 closure.


### LeanWave51: first-axis 16 witnesses and paper dependency follow-through

[Checked sources and paper dependency extensions](2026-12-17/LeanWave51/README.md). An already-running first-axis 16 batch certifies 4,348 additional strict formats. Drawing41 and paper dependency data are separately scoped. Full H3 remains open in Lean.


### LeanWave52: six-row proof closure replay and exact coverage simplification

[Replay program, results, and exact coverage audit](2026-12-17/LeanWave52/README.md). Seven six-row terminals and their 2,089 used project declarations replayed, and the paper’s strict b≥31, c≥2b, E≥2b branch now compiles. The separate FORTYEIGHT partition simplification is exact calculation, not Lean coverage. Full H3 remains open in Lean.


### LeanWave53: first-layer terminal and paper components

[Lean sources and exact verification scopes](2026-12-17/LeanWave53/README.md). Checked wide first-layer tangent witnesses, CENTERED integer-load lemmas, and MARKED shared-record linear lemmas. The compressed FORTYEIGHT coverage remains exact computation only. Full H3 remains open in Lean.


### LeanWave54: verified paper flank and fixed-quotient algebra

[Lean sources, theorem scopes and logs](2026-12-17/LeanWave54/README.md). Checked high-width portion of SIX §4 and component lemmas for the actual fixed-quotient chart and LINEAR_NEAR arithmetic. Full H3 remains open in Lean.


### LeanWave55: FORTYEIGHT Lean routing and exact-rational correction

[Lean routing and exact program replay](2026-12-17/LeanWave55/README.md). Corrects the old Python exactness claim: whole Fraction rerun retains all three sets of terminal labels and interval coverage. Separately, the Lean routing and numerical wide conditions have individual kernel replay receipts. Geometric exits and full H3 remain open.


### LeanWave56: paper-to-geometry components

[Verified components, auxiliary seed, and submission notes](2026-12-17/LeanWave56/README.md). The algebraic dominance test and compatible-coordinate two-owner frame passed ordinary Lean. The SMALL_SEAM seed has a separate finite-field certificate. Full H3 remains open.


### LeanWave57: checked SMALL_SEAM quotient determinant reduction

[Lean source, log, and separated packed inputs](2026-12-17/LeanWave57/README.md). The modular base inverse and projected inverse imply the complex determinant witness by a checked block-matrix argument. Lean verification of the concrete numerical data and the geometry remain open.


### LeanWave58: checked same-quotient and label bridges

[Lean sources and logs](2026-12-17/LeanWave58/README.md). Two successive CENTERED quotient steps and the LINEAR_NEAR reserve/matching bridge now compile with explicit inputs. The original geometric input construction and full H3 remain open.


### LeanWave59: checked SIX small-seam seed

[Lean sources and logs](2026-12-17/LeanWave59/README.md). Packed kernel checks and their lift to the literal complex matrices prove the fixed base determinant and all 26 transverse determinants nonzero. The common deformation, small-seam terminal, and full H3 remain open.


### LeanWave60: verified common ordinary and exceptional FORTYEIGHT data

[Lean sources and logs](2026-12-17/LeanWave60/README.md). WideOrdinary68 realizes ordinary outer-product and exceptional-arm data together in an adapted frame given projected independence. The common actual-label input, exterior incidence, largeFirst and full H3 remain open. In SIX, the determinant tests now produce the 26 scalar quotient equivalences and the joint 20-block linear equivalence; the analytic and contact steps remain open.


### LeanWave61: verified weighted Hall transport

[Lean sources and logs](2026-12-17/LeanWave61/README.md). EarlyTransportHall46 now compiles: weighted Hall constraints imply a bijection on actual unit labels. The paper-specific capacity inputs and tangent realization remain open.


### LeanWave62: literal SIX deformation equations

[Lean sources and logs](2026-12-17/LeanWave62/README.md). Rows64 and Polynomial64 verify the literal rank-one factor motion and identify the exact joint equation, including its invertible linear part. Solving it on a common chart and global contact exclusion remain open.


### LeanWave63: verified rational SIX curve and fixed-quotient interpolation

[Lean sources and logs](2026-12-17/LeanWave63/README.md). Checked the common rational solution method for the SIX perturbation and the FORTYEIGHT fixed-quotient rank-one interpolation. Geometric guards and the shared global configurations remain open.


### LeanWave64: verified exact residual packet capacities

[Lean sources and logs](2026-12-17/LeanWave64/README.md). EarlyHallGlue51 converts exact divisible residual capacity bounds into the hypotheses of the verified weighted Hall theorem. The cyclic data and tangent realization remain open.


### LeanWave65: guarded SIX scalar-record dominance

[Lean sources and logs](2026-12-17/LeanWave65/README.md). The checked independence and coefficient guards support a common-denominator curve in every scalar-record direction; algebraic dominance follows with a 26-element independent pure-product kernel basis. The scalar-to-core lift and global contact exclusion remain open.


### LeanWave66: SIX joint core interpolation and kernel lift

[Lean sources and logs](2026-12-17/LeanWave66/README.md). Verified the simultaneous V0 interpolation on twenty independent core vectors with one shared first-two-row increment, and the kernel decomposition after sewing. Instantiating the common projection P and full geometric hypotheses remains open.


### LeanWave67: SIX joint core record density

[Lean sources and logs](2026-12-17/LeanWave67/README.md). Verified that both outputs of the same six row maps form a dense joint record on independent core vectors. Also verified the 26 independent pure-product lifts to the sewn kernel. The spectral and image-rank conditions and the full contact argument remain open.


### LeanWave68: SIX whole sewn pure-product kernel span

[Lean sources and logs](2026-12-17/LeanWave68/README.md). With actual eigenbases of the four tail operators supplied, the rank-one core directions and 26 scalar lifts span the full sewn kernel, and the sewn map is onto. The simultaneous spectral and image-rank openings and the full contact argument remain open.


### LeanWave69: verified cyclic residual Hall specialization

[Lean sources and logs](2026-12-17/LeanWave69/README.md). EarlyHallCycle52 supplies the cyclic successor and two-exclusion bounds for the residual Hall bijection. The residual data constructed from tangent rows, seat and target glue, and full early are not yet proved.


### LeanWave70: SIX triangular seed and spectral guard

[Lean sources and logs](2026-12-17/LeanWave70/README.md). The concrete triangular seed has invertible matrices and separable relative characteristic polynomials; the attached images span and the resultant is a valid polynomial separability guard. Actual eigenbasis extraction and paper-wide integration remain open.


### LeanWave71: SIX common spectral guard and eigenbasis extraction

[Lean sources and logs](2026-12-17/LeanWave71/README.md). A single verified polynomial imposes invertibility and all four separability tests, is nonzero at the triangular seed, and yields the exact four relative eigenbases when the characteristic polynomials split. The complex algebraic-closure adapter and geometric integration remain open.


### LeanWave72: SIX complex eigenbases and actual guarded kernel

[Lean sources and logs](2026-12-17/LeanWave72/README.md). The verified complex splitting adapter discharges the previous Splits input. On the same actual row pencil a nonzero guard supplies all bases and gives a surjective sewn quotient with pure-generated kernel. Global record density and contact exclusion remain open.


### LeanWave73: SIX joint nonzero record with full pure kernel

[Lean sources and logs](2026-12-17/LeanWave73/README.md). One actual perturbation parameter preserves any given nonzero polynomial test on the fixed-chart joint core records while providing an onto sewn quotient with pure-generated kernel. Normalization to the original marked incidence and contact exclusion remain open.


### LeanWave74: SIX simultaneous marked normalization and early actual labels

[Lean sources and logs](2026-12-17/LeanWave74/README.md). One reversible shear preserves each marked domain image and fixes shared scalar cells. The two-mark coordinate span and actual packet-label embedding also compile. Generic pair transfer and full contact exclusion remain open.


### LeanWave75: two-mark conormal exclusion on a nonzero minor

[Lean sources and logs](2026-12-17/LeanWave75/README.md). The literal cross plus tail minor has nonzero determinant polynomial, and on its open the two fixed marked tangent conormals have trivial common restriction. Transfer to all moving mark pairs and the full contact exclusion remain open.


### LeanWave76: simultaneous moving-pair conormal exclusion

[Lean sources and logs](2026-12-17/LeanWave76/README.md). The actual moving-label minors yield one common nonzero polynomial. If n+E=ab and E≤2b, a configuration can pass any additional nonzero polynomial test and simultaneously have trivial common radial-annihilating conormal for all distinct marked pairs. The remaining incidence and contact bounds are not proved.


### LeanWave77: SIX exact fixed-incidence count and early receiver labels

[Lean sources and logs](2026-12-17/LeanWave77/README.md). The six-mark cell layout gives exactly 6*(b0+10)*g independent constraints for fixed disjoint test spaces; actual residual target labels also compile. The varying-flag incidence and derivative lower bound remain open.


### LeanWave78: SIX chart and linear support count, including MARKED common open

[Lean sources and compiler logs](2026-12-17/LeanWave78/README.md). Verified seven modules covering pivot-chart uniqueness, preimage and support rank-nullity, early slot load, common injectivity given local witnesses, labeled matrix projection, and the actual linear-near graph quotient. Varying-family bounds, paper-specific witnesses, and official H3 remain open.


### LeanWave79: FORTYEIGHT moving-open split and MARKED witness

[Lean sources and logs](2026-12-17/LeanWave79/README.md). WideJoin78: Lean checked; WideOpen78: Lean checked; WideRaw78: Lean checked; PaperOppositeRectangle79: Lean checked. None of these components by itself establishes the actual schedule, global tangent rank, or official H3.


### LeanWave80: pivot-kernel charts and actual placement interfaces

[Lean sources and logs](2026-12-17/LeanWave80/README.md). Checked: PaperPivotKernel80, PaperFractionParams80, PaperRationalThin80, PaperPrincipalChart80, CenteredOwnerCharge80, PaperOppPack80, OuterNearReceiverMinor54, EarlyReceiverJoin56, EarlyActualJoin80, WideLabels80. No new full domain or official H3 proof is claimed.


### LeanWave81: moving incidence charts and physical column selection

[Lean sources and logs](2026-12-17/LeanWave81/README.md). Checked: PaperNestedGraphCoeff81, PaperLocalizedPivot81, PaperPivotIncidence81, PaperSelectPivot81, PaperCellPivots81, PaperCommonDenom81, PaperJointCellChart81, PaperFiniteIncidence81, CenteredFullProjection81, PaperOwnerPoly81, WideBridgeSupport81, EarlySkeletonHall57. No new full domain or official H3 proof is claimed.


### LeanWave82: exact SIX parameter count and independence criteria

[Lean sources and logs](2026-12-17/LeanWave82/README.md). Checked: PaperSixFreeCount82, PaperChartIndependent82, PaperSixMovementBudget82, PaperRelativeChart82, PaperDerivationChain82, PaperGradientDegree82, PaperJacobianIndependent82, PaperJacobianMinor82, CenteredPacketOutput82, PaperSharedOwner82, WideOldRank82, OuterNearReceiverClear56. No new full domain or official H3 proof is claimed.


### LeanWave83: genuine kernel arcs and exact support rank accounting

[Lean sources and logs](2026-12-17/LeanWave83/README.md). Checked: PaperJetMatrix83, PaperPivotArc83, PaperFullKernelArc83, PaperRangeProjection83, PaperSchurConstantRank83, PaperSchurOnArc83, PaperInitialKernelSection83, PaperSupportEval83, PaperFixedSupport83, PaperGaleCoefficient83, PaperGaleLiftRank83, PaperExactGaleRank83, CenteredBlockSupport83, OuterNearReceiverPivots57, EarlyPairDegree59, EarlyPairPaper59, WideOldColumns83. No new full domain or official H3 proof is claimed.


### LeanWave84: remaining field audit and actual Gale coordinate bridge

[Lean sources and logs](2026-12-17/LeanWave84/README.md). Checked: PaperGaleAmbient84, PaperGaleMaxRank84, PaperGaleFlatten84, PaperGaleCoordinateRank84, PaperAffineGaleJet84, CenteredBlockSpan84, OuterNearReceiverProbe58, WideOldPoly84. No new full domain or official H3 proof is claimed.


### LeanWave85: maximal-rank kernel motion on original coordinates

[Lean sources and logs](2026-12-17/LeanWave85/README.md). Checked: PaperRankMinor85, PaperPivotPartition85, PaperBlockRank85, PaperRankJet85, PaperGaleMaxLift85, PaperGaleMotionRank85, PaperAugmented85, CenteredBasis85, OuterNearReceiverFrame59, EarlyLeafIncidence61. No new full domain or official H3 proof is claimed.


### LeanWave86: verification by exact field

[Scope audit and evidence](2026-12-17/LeanWave86/README.md). 3 of 13 full fields, unchanged. New compiled modules: PaperSupportGraph86, PaperSupportRational86, PaperPhysicalSupport86, CenteredBox88, SmallDeficitArithmetic86, SmallWideShift61. No official H3 checker result.


### LeanWave86 addendum: short small-deficit and Hall lift

[Scope audit and evidence](2026-12-17/LeanWave86/README.md). 3 of 13 full fields, unchanged. All Wave86 checked modules: PaperSupportGraph86, PaperSupportRational86, PaperPhysicalSupport86, CenteredBox88, SmallDeficitArithmetic86, SmallWideShift61, SmallDeficitShort86, EarlyLeafProduct61. No official H3 checker result.


### LeanWave87 exact long-deficit split and physical charts

[Scope audit and evidence](2026-12-17/LeanWave87/README.md). 3 of 13 full fields, unchanged. All Wave86 checked modules: SmallDeficit87, EarlyLeafPaper61, WideOldRight85, PaperReassembleArc87, PaperProjectedDerivative87, EarlySkeletonComplete64, PaperArcNormalize87, PaperProjectionDominance87, PaperArcGuard87, CenteredOrdinary94, SmallWideProfile64. No official H3 checker result.


### LeanWave88 joint incidence and checked physical kernels

[Scope audit and evidence](2026-12-17/LeanWave88/README.md). 3 of 13 full fields, unchanged. All Wave86 checked modules: PaperFibreSpecialize88, PaperFiniteFibre88, PaperFibreChartBound88, PaperSixFlagAccount88, PaperSixIncidenceTerminal88, SecondCore88, SecondCoreMany88, SecondCoreRankOne88, EarlyLegalPath65, EarlyResiduePath47, EarlyPhysicalResidue66, CenteredMixed96, SmallWideProfile65, WideOldNonEnd85, WideOrdinaryLabels88. No official H3 checker result.


### LeanWave89 normalized physical flags and rank-one kernels

[Scope audit and evidence](2026-12-17/LeanWave89/README.md). 3 of 13 full fields, unchanged. All Wave86 checked modules: PaperPhysicalFlag89, PaperNestedFlag89, PaperFlagParameter89, PaperFlagOutput89, PaperActualFlagFamily89, SecondCoreBasis89, SecondCoreBasisColumns89, EarlyPhysicalHall67, EarlyChosenMargins89, CenteredAmbientGrid97, SmallWidePackets66, WideRankCap86, WideCapacity87. No official H3 checker result.


### LeanWave90 common rational cell chart and scalar reserve

[Scope audit and evidence](2026-12-17/LeanWave90/README.md). 3 of 13 full fields, unchanged. All Wave86 checked modules: PaperJointFlagChart90, PaperPhysicalCellSplit90, PaperActualJointFlag90, PaperActualJointThin90, SecondReserve90, SecondReserveIndependent90, EarlyLeafBalance68, CenteredTwoFactor99, SmallWideRoster67, WideActualCapacity90, EarlyLeafBudget90. No official H3 checker result.


### LeanWave91 physical pivots, payments, and kernel lifts

[Scope audit and evidence](2026-12-17/LeanWave91/README.md). 3 of 13 full fields, unchanged. All Wave86 checked modules: PaperDenseOpen91, PaperFlagVariables91, PaperSixActualTests91, PaperSixCellOnto91, PaperPhysicalChartGuard91, PaperGaleWords91, PaperFullPhysicalArc91, PaperPolynomialRankGuard91, PaperGaleActualArc91, SecondReserveTrunc91, SecondReserveFamily91, SecondReserveCount91, SecondReserveDegree91, SecondReserveEval91, SecondReserveBasis91, CenteredFront100, CenteredGlobalFront101, CenteredFrontGrid102, CenteredPlanFront103, CenteredAbstractFront104, CenteredIncoming105, CenteredPlanGrid106, SmallWideLocalRows91, SmallWideLocalSpecialize91, EarlyPaidPath91, EarlyPaidCap91, EarlyExactLeafCap91, EarlyPaidPathExact91, WideRemainingCapacity91. No official H3 checker result.


### LeanWave92 actual Hall transport and common physical pooling

[Scope audit and evidence](2026-12-17/LeanWave92/README.md). 3 of 13 full fields, unchanged. All Wave86 checked modules: PaperActualFlagVariables91, PaperActualFlagCount91, PaperNestedRankGuard92, PaperGaleSupportGuard92, PaperGaleMaximumSupport92, PaperRankOpenClosure92, PaperSupportNormalizedJet92, PaperMaximalSupport92, PaperSimultaneousMax92, PaperMaximalFullSupport92, PaperFullRows92, SecondReserveContact92, SecondReserveMonic92, SecondReserveSupport92, SecondReserveMarks92, SecondReserveMarkedJet92, SecondMovingKernel92, CenteredReceiving107, SmallWideCommonLocal91, SmallWideShortPool91, SmallWideSharedMinors92, SmallWideSharedShortPool92, SmallWideActualSharedShort92, EarlyPaidHall92, EarlyPhysicalTransport92, WideUniformSchedule92. No official H3 checker result.


### LeanWave93 actual Hall transport and common physical pooling

[Scope audit and evidence](2026-12-17/LeanWave93/README.md). 3 of 13 full fields, unchanged. All Wave86 checked modules: PaperRegularGaleArc93, PaperChooseRegularArcs93, PaperSupportedRegularArc93, PaperPhysicalSlopeRecovery93, PaperSupportPivotJet93, PaperSupportRationalArc93, PaperSupportPhysicalBlocks93, PaperSupportPivotDominance93, SecondActualMarkedArc93, SecondMarkedCompensation93, SecondWholeMovingKernel93, SmallWidePrivateMiddle93, SmallWidePrivateSources93, CenteredReverse108, CenteredTightSlots108, CenteredPairedReceiving109, CenteredExterior110, CenteredExteriorDemand111, EarlyPaidMaterialize93, EarlyPaidResidualJoin93, EarlyPathPaidUnits93, WideOwnerGeneric88, WideOwnersProof93, WideOwnerSchedule93. No official H3 checker result.


### LeanWave94 actual Hall transport and common physical pooling

[Scope audit and evidence](2026-12-17/LeanWave94/README.md). 3 of 13 full fields, unchanged. All Wave86 checked modules: PaperSupportVelocityRank93, PaperRankSelectedPivot94, PaperChartVelocityMatrix94, PaperLinearChartDensity94, PaperGaleSelectedDensity94, PaperGaleVelocityLinear94, SmallWidePrivateMixed94, CenteredSuccessor112, SecondPhysicalTransverse94, EarlyPacketAtomic94, EarlyResidualPacketExact94, EarlyResidualPacketInt94, WideExternalRelation94. No official H3 checker result.


### LeanWave95 original-label transport and actual joint deformations

[Proof scope, checked sources and receipts](2026-12-17/LeanWave95/README.md). 3 of 13 fields complete; no new complete field. New guarded compiler passes: EarlyPaidSourceFibre93, EarlyPaidTargetFibre93, EarlyPaidCostBound95, EarlyFullPaidPackets94, EarlyFullPaidPackets95, SecondJointMarked95, PaperGaleRankSelected94, PaperGaleGraphKernel95, PaperChartVelocityMatrix95, SmallWideElementaryLong95, SmallWideElementaryMixed95, CenteredReverseStep113, CenteredReverseChain114, WideConstantExterior95. No official H3 checker acceptance. The previous entry heading is LeanWave94; its internal “Wave86” label refers to that Wave94 list.


### LeanWave95Addendum ordered receiver intervals and quotient velocity

[Proof scope, checked sources and receipts](2026-12-17/LeanWave95Addendum/README.md). 3 of 13 fields complete; no new complete field. New guarded compiler passes: EarlyPaidTargetInterval95, PaperGaleQuotientRank95, SecondJointDensity96. No official H3 checker acceptance. This addendum follows the Wave95 checkpoint.


### LeanWave95Bridge injective consecutive targets and exact physical tangent rank

[Proof scope, checked sources and receipts](2026-12-17/LeanWave95Bridge/README.md). 3 of 13 fields complete; no new complete field. New guarded compiler passes: EarlyPaidTargetInjective95, PaperGalePhysicalMotion95. No official H3 checker acceptance. This addendum follows the Wave95 checkpoint.


### LeanWave96 third-gap physical allocations

[Proof scope, checked sources and receipts](2026-12-17/LeanWave96/README.md). 3 of 13 fields complete; no new complete field. Closed exactly 1 prior bundle: early item 3, the physical allocation at the paper margin hypotheses. Early now 6 remaining bundles; combined estimate 76, with shared work counted in more than one field. New guarded compiler passes: EarlySpecifiedPrefixJoin96, EarlyFullConsecutivePackets96, EarlyPaidTargetReorder96, EarlyPaidPhysicalModulo96, EarlyClassRoster96, EarlyPhysicalMulticlass96, EarlyResidualPhysicalModulo96, EarlyResidualPhysicalCover96, EarlyWeightedSlots96, EarlyWeightedFrame96, EarlyGlobalWeightedSlots96, EarlyThirdGapFrame96, EarlyFullBoundaryPackets96, EarlyFullPrefixPackets96, EarlyPhysicalPacketPlanCore96, EarlyHallPacketPlan96, EarlyPacketCyclicSlots96, EarlyPhysicalPacketPlan96. No official H3 checker acceptance. 


### LeanWave97 actual tangent row construction

[Proof scope, checked sources and receipts](2026-12-17/LeanWave97/README.md). 3 of 13 fields complete; no new complete field. No extra bundle closed: 76 remaining (early: 6), 3 of 13 fields complete. Full common raw-data receiver rank remains open. New guarded compiler passes: EarlyActualPlanLadder97, EarlyChargedAnchors97, EarlyChargedChart97, EarlyChargedCore97, EarlyChargedCount97, EarlyChargedKernel97, EarlyChargedRealize97, EarlyCommonMixedChart97, EarlyComplementPivots97, EarlyCyclicGrid97, EarlyCyclicMomentChart97, EarlyCyclicPivotPlan97, EarlyFullPivotWitness97, EarlyGenuineCoreSlots97, EarlyGenuineMixedSlots97, EarlyGenuinePackedSlots97, EarlyLadderRoster97, EarlyMixedReceiverRank97, EarlyMomentPivots97, EarlyPacketLadder97, EarlyPureLadder97, EarlyPureReceiverChart97, EarlyPureReceivingFilled98, EarlyPureProductRank98, EarlyThirdSlotLift99, EarlySecondGapReceiverRank99, EarlyMixedPlanLadder98, EarlySecondGapRawRank100. No official H3 checker acceptance. 


### LeanWave97Addendum cyclic and moment geometry joins

[Proof scope, checked sources and receipts](2026-12-17/LeanWave97Addendum/README.md). 3 of 13 fields complete; no new complete field. No extra bundle closed: 76 remaining (early: 6), 3 of 13 fields complete. New guarded compiler passes: EarlyCyclicMixedGrid97, EarlyMomentPlanLadder98, EarlyMomentMixedPlanLadder98. No official H3 checker acceptance. 


### LeanWave98 pure common ambient receiver minors

[Proof scope, checked sources and receipts](2026-12-17/LeanWave98/README.md). 3 of 13 fields complete; no new complete field. No extra bundle closed. Plan remains 76 bundles, early 6, full fields 3 of 13. New guarded compiler passes: EarlyCanonicalPureLadder99, EarlyCyclicHeads98, EarlyFixedMiddleExterior104, EarlyFixedMiddleGlue98, EarlyFixedMiddleSlots103, EarlyFixedMomentExterior98, EarlyFixedPureGeometry98, EarlyLiteralReceiverMinor101, EarlyLocalAmbientReceiver98, EarlyLocalAmbientSeed98, EarlyOriginalExterior98, EarlyPhysicalPacketCenters98, EarlyPhysicalTagFill105, EarlyPlanCenterPremises99, EarlyPureCyclicAmbient98, EarlyPurePhysicalSupport98, EarlyPureSlotAccount99, EarlyPureSlotLadderMatch98, EarlyPureSlotLists98, EarlyPureSlotPart99, EarlySlotThirdWitness102, EarlyTicketLadderOrigin100, EarlyUnusedExterior98, EarlyFrozenThirdSlot97. No official H3 checker acceptance. 


### LeanWave98Addendum physical-plan completion with exact occupied origin gate

[Proof scope, checked sources and receipts](2026-12-17/LeanWave98Addendum/README.md). 3 of 13 fields complete; no new complete field. No extra bundle closed. Plan remains 76 bundles, early 6, full fields 3 of 13. New guarded compiler passes: EarlyPurePlanCompletion100. No official H3 checker acceptance. 


### LeanWave99 actual pure ticket origins and geometry

[Proof scope, checked sources and receipts](2026-12-17/LeanWave99/README.md). 3 of 13 fields complete; no new complete field. Pure full-sender-margin geometry closed from the numerical (1),(2) hypotheses. Whole geometry bundle and 10 incomplete fields remain open. Plan: 76 bundles, early 6, full fields 3 of 13. New guarded compiler passes: EarlyCanonicalPurePhysical101, EarlyChargedThirdFixture102, EarlyCyclicPureGeometry99, EarlyPositiveTicketOrigin99, EarlyPureNumericGrid102, EarlyPureNumericPlan101, EarlyPurePlanNumericBook102, EarlyTwoDefectClass99, EarlyChargedFixture99. No official H3 checker acceptance. 


### LeanWave100 third-gap analytical numeric application and submission scope

[Proof scope, checked sources and receipts](2026-12-17/LeanWave100/README.md). 3 of 13 fields complete; no new complete field. Actual pure analytic width branch of THIRD_GAP §3 verified. Direct-four equality and bounded complement separate. Original whole-frame count remains 76, with 3/13 full fields. New guarded compiler passes: EarlyBalancedClassCounts100, EarlyBalancedClassMargins100, EarlyBalancedOwners100, EarlyBalancedParity100, EarlyExactProportionalRound103, EarlyOfficialAxisDraft100, EarlyThirdAnalyticBalance100, EarlyThirdAnalyticGrid100, EarlyThirdBalancedApplication100, EarlyThirdBalancedPointwise100, EarlyThirdBalancedSlack104, EarlyThirdBudgetIdentity100, EarlyThirdGridFromQuotas100, EarlyThirdGroupBalance100, EarlyThirdHallSlack100, EarlyThirdParity100, EarlyThirdPopulation100, EarlyThirdRankSurplus100, EarlyThirdRankWindow100, EarlyThirdReceiverCeiling100, EarlyThirdRoundFromSlack104, EarlyThirdRoundedBounds100, EarlyTwoClassRound103. No official H3 checker acceptance. 


### LeanWave101 third-gap literal width and gate arithmetic

[Checked arithmetic and finite scope](2026-12-17/LeanWave101/README.md). ThirdCriticalDeficit101, ThirdNegativeWidthArithmetic101, ThirdNegativeCriticalWidth101, ThirdGapCheckedGates101, ThirdCanonicalCriticalBand101. Exact direct-four ceiling selector and negative canonical width; geometry dispatch and remaining finite verification not claimed. 3/13 full fields; 76 planned bundles remain.


### LeanWave102 third-gap dispatch and original cyclic-shift packets

[Checked dispatch, physical plan, and open geometry](2026-12-17/LeanWave102/README.md). ThirdFourOwnerWidth101, ThirdRouteComplete101, ThirdRouteElimLiteral101, ThirdConsecutivePackets102, ThirdShiftRoute102, ThirdShiftPhysicalPlan102, ThirdCyclicShiftPlan102, ThirdFourSignedDelivery102, ThirdFourExactTrigger102, ThirdShiftCapacity102. Exact five-way dispatcher, contiguous original-label packets, legal third cyclic shift, and local signed/weighted transfer identities. Direct-four GridSpan and remaining finite verification not claimed. 3/13 full fields; 76 planned bundles remain.


### LeanWave102Addendum third-gap word and finite certificates

[Checked dispatch, physical plan, and open geometry](2026-12-17/LeanWave102Addendum/README.md). ThirdFourWord102, ThirdFourSmallThreshold102, ThirdFourActualDelivery102, ThirdFourAllReceiverCapacity102, ThirdFourFiniteDelivery102. The four previously unlocated exceptional grid-span cases are now proved at the original critical rank; the eight-case joint roster therefore has individual Lean proofs for all entries (four prior receipts, four new). The full third-gap selector and remaining general geometry are not closed. 3/13 full fields; 76 planned bundles remain.


### LeanWave103 third-gap actual owner join and five-axis certificates

[Checked dispatch, physical plan, and open geometry](2026-12-17/LeanWave103/README.md). . Actual original-grid direct-four branch at a>=5 verified under its exact arithmetic gate (no geometric premise), plus twenty first-axis-five certificates and a portable replay of the four earlier exceptions. Remaining third-gap and full H3 not claimed. 3/13 full fields; 76 planned bundles remain.


### LeanWave104 third-gap divisible branch and incremental exact grids

[Checked dispatch, physical plan, and open geometry](2026-12-17/LeanWave104/README.md). . The entire divisible branch and first-axis-eight third gap are closed at actual GridSpan. New pointwise increment 256, cumulative 603 separately audited dimensions. Full third-gap and official H3 remain open. 3/13 full fields; 76 planned bundles remain.


### LeanWave105 third-gap canonical owner shortage and dispatch refinement

[Checked dispatch, physical plan, and open geometry](2026-12-17/LeanWave105/README.md). Exact ceiling shortage and general thin bound, checked t=2/t=3 arithmetic lists, and 32 new actual finite-mask certificates (635/7995); low-layer GridSpan and proposed reduction verdict not claimed. 3/13 full fields; 76 planned bundles remain.


### LeanWave105Addendum third-gap low positive layers and checker outcome

[Checked low layers and checker receipt](2026-12-17/LeanWave105Addendum/README.md). Full GridSpan verified in the third-gap positive canonical t=2 and t=3 layers. Checked dispatcher integrates prior gates. Eleven axis-six widths verified. Official dry run faulted at merged dependency (Lean exit 137), before candidate checking. 3/13 full fields; 76 planned bundles remain.


### LeanWave105SixAxis third-gap first axis six completed

[Checked a=6 for every width](2026-12-17/LeanWave105SixAxis/README.md). The actual GridSpan theorem now covers a=6, every b≥6, c=a+b+1, using all fifteen new pure-packet certificates. 3/13 full fields; 76 planned bundles remain.


### LeanWave106 third-gap small axes and canonical construction

[Checked proofs and open conditions](2026-12-17/LeanWave106/README.md). Third-gap canonical positive through t=4; structural nonoverlap; a=6 integrated; 256 more finite masks (891/7995) checked. 3/13 full fields; 76 planned bundles remain.


### LeanWave106Addendum all-width first axis four

[Checked axis four for the third gap](2026-12-17/LeanWave106Addendum/README.md). First axis four, third gap c=b+5, complete exact GridSpan for every width b≥4 with strict compiler and separate kernel replay. 3/13 full fields; 76 planned bundles remain.


### LeanWave106FiveAxis all-width first axis five and canonical layer five

[Checked axis five and canonical layer five](2026-12-17/LeanWave106FiveAxis/README.md). Verified actual third-gap GridSpan for a=5 and all b≥5: 21 exact pure-packet endpoints, 15 typed small-width certificates and a verified final join. The complete positive canonical t=5 GridSpan (including all 110 thin cases) is also strictly verified. 3/13 full fields; 76 planned bundles remain.


### LeanWave107 interval transport, literal residuals, and geometric audits

[Checked interval and remaining proof obligations](2026-12-17/LeanWave107/README.md). Complete 7995-point maskless GridSpan catalog in 106 stride runs and 126 endpoint rows, zero individual masks needed; a=4..8 third gap integrated; new exact CENTERED/PROJECTIVE/FORTYEIGHT bridges. H3 globally still open. 3/13 full fields; 76 planned bundles remain.


### LeanWave107Geometry from finite Centered plans to the original grid

[Verified common-configuration geometry](2026-12-17/LeanWave107Geometry/README.md). CENTERED: finite labelled plan to actual common full rank and official GridSpan, without rank premises. Exact numerical coverage still open. PROJECTIVE_RECORD P to genuine nonlinear full-record dominance before selected-radial quotient checked. Unsubmitted complex-cap reduction and checker diagnostics kept separate. 3/13 full fields; 76 planned bundles remain.


### LeanWave107Disjoint strict separation of third-gap residuals

[Checked signed dispatch and scoped census](2026-12-17/LeanWave107Disjoint/README.md). The proven dispatch now sends only negative canonical budget to finite callback. Independent arithmetic census yields 478 relative unresolved slots before further existing-proof reuse, not unproven math; unbounded thin positive separate. 3/13 full fields; 76 planned bundles remain.


### Long rectangular H3: checked geometric bridges and routing

[Proof boundaries, code and verification receipts](2026-12-17/LeanWave108/README.md). FORTYEIGHT §2: the genuine maximum-rank Jacobian relation implies the per-label restricted-Hessian radical condition, with an explicit fixed-coefficient conormal and a replayable local block proof. No global converse, new whole PaperInputs field, or official submission is asserted.


### Long rectangular H3: checked geometric bridges and routing

[Proof boundaries, code and verification receipts](2026-12-17/LeanWave108Links/README.md). The third-gap compact catalog removes the checked 28 supplemental rows (95 distinct widths), with literal GridSpan and backwards integration. Verified PROJECTIVE_RECORD descent on genuine shared configurations and the CENTERED label/correction selection. Whole PaperInputs: 3/13; official H3 and submission still open.


### Long rectangular H3: checked geometric bridges and routing

[Proof boundaries, code and verification receipts](2026-12-17/LeanWave108GeometryTail/README.md). PROJECTIVE_RECORD section 4: composed the fixed numeric (P) or the three-cut criterion with the exact shared-configuration descent; checked E-dimensional genuine record density. HIGHER and the resulting GridSpan remain open.
Also checked the two local scaling directions in the genuine FORTYEIGHT Hessian radical; the global contact exclusion is not claimed.


### Long rectangular H3: checked geometric bridges and routing

[Proof boundaries, code and verification receipts](2026-12-17/LeanWave108Final/README.md). FORTYEIGHT: verified the exact two-dimensional scaling kernel using the transversality output, and survival of genuine nonstationary directions. Existence of those directions and global contact bounds remain separate.
CENTERED: the ordered-paper-packet selector also produces actual signed Charge and safe Correction objects; whole-plan assembly is still open.
Recovered the original binary (9,9,19) witness by its fixed SHA and removed that actual callback obligation without replacing the witness or claiming Wing as a whole.
The three selected historical Wing roots also replay through to critical GridSpan: (19,22,42), (20,20,41), (24,24,49).
All four fixed joint examples now connect to the disjoint negative callback and exact backwards route, with actual critical plateau-end hypotheses checked.
Verified the simultaneous true PROJECTIVE_RECORD two-arm tangent readout on the same genuine quotient with shared cells. HIGHER and whole H3 are not closed.


### Long rectangular H3: finite slot books and unified routing

[Proof boundaries, code and verification receipts](2026-12-17/LeanWave109/README.md). Verified CENTERED conversion of finite slot books and compressed per-label assignments to true common GridSpan. The numerical existence of books on the full CENTERED region remains separate.
Unified the original and supplemental intervals plus all four historical points in one signed grid and exact backwards route (8,094 distinct widths verified); nonnegative thin and remainder negative callbacks still open.
The HIGHER audit identifies the remaining actual moving-flag fibre link and checks the exact primary-cell count without double-counting crosses.
A verified remainder condition now also removes matching-compatible positive thin cases from that branch, and proves that uniform owner matching cannot settle its new complement.
The concrete CENTERED endpoint has checked ingredients and a first pure-natural receipt, not yet a checked final GridSpan.


### Long rectangular H3: finite slot books and unified routing

[Proof boundaries, code and verification receipts](2026-12-17/LeanWave109Family/README.md). The checked uniform-owner reuse covers the actual infinite thin family (5k,20k−2,25k−1), k≥6, with membership and critical GridSpan both verified.


### Long rectangular H3: finite slot books and unified routing

[Proof boundaries, code and verification receipts](2026-12-17/LeanWave109Centered/README.md). Closed and rechecked the concrete CENTERED proof GridSpan(25,25,89;407) from all 25 numerical slot receipts through typed erasure and the actual shared-configuration geometry. Five lightweight split groups first, then terminal Lean/leanchecker without increased cap. The whole CENTERED field remains open.


### Long rectangular H3: geometric constructions and finer residuals

[Proof boundaries, code and verification receipts](2026-12-17/LeanWave110/README.md). FORTYEIGHT became conditional only on the actual joint pure-arm injectivity at this local step: Lean proves that injectivity excludes every all-first-stationary relation with nonzero pair image.
Reused 125 Wing roots via a shared checked DAG and actual GridSpan, with signed and backwards adapters. The exact-arithmetic finite negative census is 387 widths after subtracting these (before other routes), not an H3 total.
Pinned the 53-module CENTERED dependency/replay closure and byte-identical generator; kept resource audit separate from mathematical coverage.
Verified actual GridSpan from valid ordered nonuniform multi-target star schedules, and CENTERED fill of ordinary vacancies from the existing partial books and budget. HIGHER contact ranks are local ingredients; existence of all required schedules and the generic moving flag remain open.
Under simultaneously supplied real support arcs and rank guards, the formal HIGHER fibre step now gives the joint flag dimensions and actual polynomial separation; those guards on dense record bases remain to be constructed.
Tight paired CENTERED now terminates at an exact scalar criterion (two opposite-order packet loads and D≥eK−N) with no assumed geometric rank or prefilled exterior seats; uniform numeric feasibility remains to be proved.


### Rectangular H3: paper proof from the exact final statement

[Proof boundaries, code and verification receipts](2026-12-17/PaperProofFromH3/README.md). Paper-first manuscript: exact quantifier and integer-grid reduction, same-configuration quotient, constant-rank projection and complete disjoint scope. Corrected an invalid STATIONARY_FOURIER inequality and proved the replacement capacity bound for all strict long third axes. The complete self-contained H3 proof and submission are not asserted.
Added pinned local-coverage and CENTERED audits and an explicit HIGHER fixed-record fibre supplement conditional on the actual contact identities and dominance. No new formalization or official acceptance is claimed.


### Rectangular H3: common projective record and coverage

[Proof boundaries, code and verification receipts](2026-12-17/PaperProofFromH3-Projective/README.md). M: gives a common-configuration proof of projective record dominance under (P). M+C: independently replays all 1,172 cover leaves, auditing their parameter inclusion and inequalities; not a tangent-rank computation. Fixes the Fourier small-axis addendum's TeX. O: downstream contact-rank comparisons and width geometry and all-axis integration are separate; no Lean change. M: the contact identities are derived separately from the true conormal bundle, at both support ranks.
C: independent FORTYEIGHT traversal expands 1,439 outer leaves to 7,384 terminal boxes.


### Rectangular H3: contact-rank contradiction and realized configurations

[Proof boundaries, code and verification receipts](2026-12-17/PaperProofFromH3-RankContradiction/README.md). M: derives the common radical and short-set exact flag estimate, including full support, using the genuine conormal family. The estimates feed the PROJECTIVE_COVER defect contradiction. No Lean work or upstream submission.
The projective obstruction contradiction yields the official grid witness for all formats routed to the 882 terminal projective boxes, distinct from the width exit.
M+C: reconstructs CENTERED negative-budget geometry on one physical point configuration; both exact arithmetic guard programs reproduce the archived result records (32,830 noncanonical formats). Canonical cases use the prior theorem.
M: connects all 92 width leaves to literal tangent full rank using the frozen allocation lemmas; row 10 is combined relative to the earlier exits and these pinned paper dependencies. Does not certify global H3 or the a>=48 width geometry.


### Rectangular H3: large-axis proof audit

[Proof boundaries, code and verification receipts](2026-12-17/PaperProofFromH3-LargeAxis/README.md). M: supplies the actual common-configuration selection, moving-radial coefficient bound and uniform correlated-cut evaluation for the FORTYEIGHT mixed exits. C: recovers the exact terminal classification, not rank sampling. O: previously proved routes and their imported geometry remain listed as inputs; no complete standalone paper or Lean acceptance is claimed.

M: analytic high-layer width gates and joint genuine exception restrictions close the high-layer width exit on 48–64 relative to pinned allocations and normalized columns.

M+C: adds the same-configuration arguments and exact fixed replays for BRAID_WINDOW (row 9) and UPPER47 (row 12), subject to each stated prior input.

M: records the exact pivot-incidence contradiction for SIXTYFIVE under arbitrarily correlated full-spark coefficients.


### Rectangular H3: actual exterior-mark incidence and FIRST_1000 checkpoints

[Paper and exact-comparison receipts](2026-12-17/PaperProofFromH3-ExteriorAndFirst1000/README.md). M: proves the genuine exterior-mark rank test and its application to the multi-owner width gates; independently records actual whole-plane Hessian and old-coefficient incidence and the capped-ratio/outer-code and near-diagonal realization steps of FIRST_1000, with original geometric inputs explicitly marked. C: exact rational endpoint inequalities in §§4–5, not tensor rank sampling. O: short private-donor paths and parts of the original conormal, split-column/local G52B, polynomial saturation and short near-diagonal inputs remain imported. Standalone all-H3 paper, Lean and official submission not claimed.


### Rectangular H3: actual nodal factors, divided columns, and SECTOR local rank

[Paper and exact-comparison receipts](2026-12-17/PaperProofFromH3-NodalAndLocalRank/README.md). M: saturated actual nodal factors and the matched-minor bound on the *joint* rank loss; same-configuration divided columns with no spill and both G52B local ranks needed by SECTOR; audited near-diagonal rounding and short-gap handoff. O: retain the distinct short-gap single-donor inputs and earlier contact/other-axis dependencies as explicitly listed. No numerical rank sampling, Lean work, official submission, or all-H3 standalone claim.


### Rectangular H3: the proof budget traced back from the official conclusion

[Paper and exact-comparison receipts](2026-12-17/PaperProofFromH3-BackwardLedger/README.md). M: common genuine quotient and strict constant-R endpoints, audit of the three proof slices, actual PACKETS31 charged relation lift, FOLDED quotient completion, and short-diagonal two-slot split via actual quotients. C: integer finite partition and charge counts are not rank computations. O: retained cited inputs (notably SPLIT_LADDER receiver, FOLDED exclusions and unsplit G51/G52A) are named; no standalone all-H3 proof, Lean or official submission is claimed.


### Rectangular H3: FOLDED obstruction and original unsplit receiver ranks

[Paper and exact-comparison receipts](2026-12-17/PaperProofFromH3-FoldedAndUnsplit/README.md). M: actual shared-cross conormal exclusion; literal multibatch radical construction; scalar-to-geometry gates for uniform and linear-width FOLDED; actual original unsplit local rank in FIRST_1000 short-diagonal, with ordinary-row completion instead of augmented/pooling premises. C: exact rational endpoint comparisons, not tensor-rank sampling. O: retain named prior contact identities, width/deficit exits and genuine normalization; do not infer standalone all-H3, Lean verification or official acceptance.


### Rectangular H3: actual record and receiver witnesses on the small and narrow ranges

[Paper and exact-comparison receipts](2026-12-17/PaperProofFromH3-SmallActualRecords/README.md). M: same-configuration differential for full and exceptional records, full-row-marked transpose, crossed-cell endpoint gates, genuine LOWER Hall/centered/split/extra completions, and TWELVE-wide connector for axes 13–24. C: independently reproduced all UPPER35 auxiliary tests and the full LOWER allocation run; also independently reproduced all 3,031 LOWER34 auxiliary systems over all four shards, byte-identical. O: named prior fan/core, canonical/divisible/reduced and wide packet/REP inputs retained; no all-H3 standalone proof, Lean work or official submission.


### Rectangular H3: width-free THIRD and selected small first-axis leaves

[Paper and exact-comparison receipts](2026-12-17/PaperProofFromH3-ThirdAndSmallAxes/README.md). M: actual THIRD marked-record and scalar-reserve connectors, true banded annihilator state and literal minor lift, finite conormal endpoint conditions, plus four-row odd polynomial endgame, five-row two-batch radical graph and six-row analytic/finite interface. C: full archived THIRD bounded rank replay matches all 2,282 band endpoints, with 980 direct requests after strict master exits; two six-axis joint certificates reproduced. O: listed high-width and small-axis imported geometry remains; no all-H3 standalone paper, Lean check or official submission.


### Rectangular H3: live FIVE and genuine short, odd-four and third-width handoffs

[Paper and exact-comparison receipts](2026-12-17/PaperProofFromH3-ActualSeams/README.md). Live FIVE excludes its three dense endpoints (all (c=L+3)); the 26 actual chain endpoints replay byte-identically. Supplement: same-stratum odd FOUR and genuine HIGHER/POLES kernels with exact scalar gates; short-third first-order lift, ten replays and 39 audited starts. Fixed dependencies and unresolved standalone portions explicit; Lean remains paused.


### Rectangular H3: odd FOUR balanced and FIVE width handoffs

[Paper and exact-comparison receipts](2026-12-17/PaperProofFromH3-FourFive/README.md). Actual odd FOUR balanced rank uses a square-pencil construction in the weak-budget D=0 case; companion paired branch remains cited. Wide FIVE has exact analytic overlap and actual normalized repeat rows/common receiver ranks. Narrow FIVE corrects an omitted reference and certifies 126 actual fixed-rank endpoints instead of 148 format-specific records; the separate small deficit seam is retained. No Lean or official submission.


### Rectangular H3: the thirteen strict H3 branches connected to one literal theorem

[Paper and exact-comparison receipts](2026-12-17/PaperProofFromH3-Integrated/README.md). Six paper sections assemble the inherited strict-domain proofs in 13 disjoint branches into the same literal marks-first H3 statement. Fixed theorem assumptions, modular and scalar replays, citation repairs, and inherited limitations are explicit. Prior audit §§18–19 math rendering repaired without changing claims. No new Lean or official checker.


### Rectangular H3: single-file offline reader and replay bundle

[Paper and exact-comparison receipts](2026-12-17/PaperProofFromH3-OfflineBundle/README.md). The offline reader embeds the existing 13-branch proof, its fixed source appendices and internal references; the companion archive contains source versions, scripts and receipts. HTML internal targets and archive hashes are checked. This is a publication integration, not an independent mathematical reproof or a Lean/checker run.


### Rectangular H3: proof dependency order and checked Lean adapter

[Paper and exact-comparison receipts](2026-12-17/PaperProofFromH3-LeanOrder/README.md). The thirteen strict paper branches map to three individually checked archived middle signatures and ten open fields. The incremental early-first adapter compiles and passes a local kernel replay without additional axioms. The roadmap separates source reuse, residual geometry, local replay, and official verification. It is not an unconditional whole-H3 proof.


### Rectangular H3: shared formalization work and checked residual links

[Paper and exact-comparison receipts](2026-12-17/PaperProofFromH3-LeanRound127/README.md). Successful independent lane builds and exact archived shape recovery. Genuine witnesses, conditional interfaces, and unverified future integration are recorded separately; no unconditional full H3 or upstream submission.


### Rectangular H3: atomic paper proof of jointly coded real pair arms

[Paper and exact-comparison receipts](2026-12-17/PaperProofFromH3-FourierAtomic/README.md). One atomic paper item: jointly coded actual second arms, from finite one-batch constructions through the two conic charts, cyclic exact elimination, no virtual arms in the output, common nonzero polynomial on physical marks, and the pre-existing Lean stationary handoff. Scope excludes full mixed/contact H3 and does not claim new Lean verification.


### Rectangular H3: checked formalization components of the stationary Fourier item

[Paper and exact-comparison receipts](2026-12-17/PaperProofFromH3-FourierLean/README.md). Checked Lean components for the atomic stationary-Fourier plan: conic owner charts, exact cyclic Fourier reduction and zero solution, literal augmented columns to quotient injectivity, and genuine conditional global/defect handoffs. The universal actual one-batch rank witness is still absent; no native certificate, full H3, or official checker claim.


### Rectangular H3: stationary Fourier actual-column witnesses and replay comparison

[Checked results and scope](2026-12-17/PaperProofFromH3-FourierWitness/README.md). The actual proof of stationary Fourier for arbitrary nonintegral batches is not yet fully formalized. This update preserves old files, checks concrete integral and projected nonintegral components separately, and measures clean local versus incremental replay without claiming end-to-end speedup.


### Rectangular H3: parallel Lean implementation of the fixed paper

[Checked results and scope](2026-12-17/PaperProofFromH3-LeanImplementation/README.md). Lean implementation and verification are tracked separately. No new assumption or placeholder is counted as a completed official H3 proof.


### Rectangular H3: stationary Fourier exact witness integration and parallel Lean implementation

[Checked results and scope](2026-12-17/PaperProofFromH3-FourierIntegration/README.md). The stationary Fourier coded-arm genericity theorem is now fully checked, including the short nonintegral branch and one supported local witness for each actual batch. This is not the final rectangular H3 theorem.


### Rectangular H3: correlated cuts and actual contact motion with parallel H3 Lean implementation

[Checked results and scope](2026-12-17/PaperProofFromH3-CutsAndMotion/README.md). No final rectangular H3 proof is claimed. The narrow results are formal statements of cut rank, contact motion or intermediate paper obligations.


### Rectangular H3: actual outside full spark and evaluation of correlated cuts

[Checked results and scope](2026-12-17/PaperProofFromH3-OutsideSparkAndEvaluation/README.md). The direct outside relation ranks are uniform in the actual polynomial family. Conditional terminal pieces and unproved geometric/selector obligations are kept separate from completed H3.


### Rectangular H3: owner-local evaluation and balanced support

[Checked results and scope](2026-12-18/PaperProofFromH3-OwnerLocalFields/README.md). Lean proves a single balanced owner specialization preserving the incidence budget and proportional support, with algebraically independent first marks. The generic mixed incidence input, column evaluation and final H3 assembly are separate; CENTERED and SIX_ONE advances do not close those branches.


### Rectangular H3: explicit owner pivot and cut evaluation

[Checked results and scope](2026-12-18/PaperProofFromH3-OwnerPivotEvaluation/README.md). The same-mark evaluation, balanced specialization and scalar comparison are joined directly to all 938 verified mixed rows. Actual generic geometry and profile coverage are still required. CENTERED histogram-to-GridSpan and SIX_ONE local two-bin surjectivity are separate verified advances, not a complete H3 proof.


### Rectangular H3: actual contact incidence and mask decoder

[Checked results and scope](2026-12-18/PaperProofFromH3-ActualIncidenceAndMaskDecoder/README.md). Record formal verification of actual-contact incidence bridges and arithmetic-to-geometric mask decoding. Conditions generating the generic mixed witness and universal profiles remain separate. No complete H3 proof or submission is claimed.


### Rectangular H3: field audit and true-contact sections

[Checked results and scope](2026-12-18/PaperProofFromH3-FieldAuditAndSections/README.md). The literal 13 fields remain at 3 independently verified unconditional archives and 10 open. New formal work strengthens the same-mark mixed contact width, the nonfull PROJECTIVE link and exact CENTERED mask decoding; it is not an all-format proof or an official submission.


### Rectangular H3: true incidence and stopped markers

[Checked results and scope](2026-12-18/PaperProofFromH3-TrueIncidence/README.md). Lean and independent kernel replay verified the true mixed packet selection and uniform incidence exit, and the actual stopped-marker rank-one realization and annihilation. The 3/13 unconditional field count is unchanged; full-only radical generation and the projective all-rank contradiction remain open.
The original-label CENTERED histogram now connects directly to GridSpan; full-domain acceptance of the guards remains open.


### Rectangular H3: actual Hessian and projective gates

[Checked results and scope](2026-12-18/PaperProofFromH3-ActualGates/README.md). Lean verified the mixed packet construction from the actual Hessian, genuine-motion stopped gates in the projective quotient, and a common nonzero SIX_ONE perturbation. Universal Hessian lower bounds, higher fixed-record rank comparison, and the final block-bank lift remain. Three of thirteen fields are unconditionally checked.


### Rectangular H3: actual endpoint certificate and chart advances

[Checked results and scope](2026-12-18/PaperProofFromH3-EndpointCertificate/README.md). Archived the true LongSecond endpoint (13,22,181) modular rank certificate separately from Lean, plus checked CENTERED cyclic construction, actual contact profile, PROJECTIVE coordinate coflag gates, and SIX_ONE concrete assembly. The endpoint's certificate-to-kernel wiring and the unclosed field obligations remain.


### Rectangular H3: exact normalized chart and maximum fibre

[Checked results and scope](2026-12-18/PaperProofFromH3-ExactChart/README.md). Verified explicit descended record chart, true joint maximum conormal profile, and actual same-label CENTERED capacity-to-grid. The higher contradiction, actual analytic profile bounds, and full all-format acceptance remain; completion count is 3/13.


### Rectangular H3: concrete reduced checks and bottlenecks

[Checked results and scope](2026-12-18/PaperProofFromH3-ActualBottlenecks/README.md). Added kernel-safe packed replay for the literal LongSecond tail minor, all-primary nonuniform CENTERED construction, actual joint contact roster, and HIGHER rank comparison pieces. Literal certificate-to-geometry identification, compatible Gale-fibre movement and universal coverage remain separate.


### Rectangular H3: shared receiver and factored certificate checks

[Checked results and scope](2026-12-18/PaperProofFromH3-Reuse146/README.md). Continued shared receiver reduction, exact actual radial mark binding and factored tail checks, and CENTERED overlap capacity without mask search. All-format geometry, full endpoint replay and remaining fields are not claimed.


### Rectangular H3: analytic two colour reachability and actual charge

[Checked results and scope](2026-12-18/PaperProofFromH3-TwoColourAndActualCharge/README.md). Added checked analytic weight-interval extension and actual higher-flag charge, plus physical SIX_ONE frame and compact LongSecond operations. No new unconditional top-level field is claimed.


### Rectangular H3: row 4 only: exact caps and actual NEAR and core fans

[Checked results and scope](2026-12-18/PaperProofFromH3-Row4Only/README.md). User requested only paper row 4 (smallWide). Verified exact endpoint reduction and literal NEAR head estimates and advanced actual upper CORE_FANS structures. This does not close row 4; row 13 left untouched.


### Rectangular H3: row 4 only: sharp receiver bounds and lightweight certificates

[Checked results and scope](2026-12-18/PaperProofFromH3-Row4Certificates/README.md). Continued only item 4 smallWide: sharp actual packing, lightweight shift-check receipts, stopping rule for pure upper band, and upper CORE_FANS reduction. No unconditional item closure and no item 13 changes.


### Rectangular H3 item 4: REP completion and literal rank witnesses

[Source, verified scope and open bridges](2026-12-18/PaperProofFromH3-Row4ActualRanks/README.md). Verified literal REP completion from grouped ranks, the zero-tail NEAR packet geometry and actual GridSpan at (19,65,87), and the first CORE_FANS cross-rank and actual quotient charts. This does not close item 4 or change item 13.


### Rectangular H3 item 4: plain residual replay and shared proof steps

[Source, verified scope and open bridges](2026-12-18/PaperProofFromH3-Row4PlainAndShared/README.md). Continued only item 4: common checker for the plain NEAR12 residuals with actual grid endpoints, paired-tail coefficient and kernel steps, REP symmetry on one actual parameter value under explicit relabeling, and shared seam/atlas/core reductions. Item 4 is not yet closed; item 13 is unchanged.


### Rectangular H3 item 4: paired-format grid and coverage update

[Verified scope, dependencies and remaining coverage](2026-12-18/PaperProofFromH3-Row4OrdinaryGrid/LEDGER.md). No full-domain closure is claimed.


### Rectangular H3 item 4: common catalog Lean proof

[Verified scope, dependencies and remaining coverage](2026-12-18/PaperProofFromH3-Row4CatalogLean/LEDGER.md). No full-domain closure is claimed.


### Rectangular H3 item 4: receiver bundles for (17,76,147)

[Verified scope, dependencies and remaining coverage](2026-12-18/PaperProofFromH3-Row4Grid1776147/LEDGER.md). No full-domain closure is claimed.


### Rectangular H3 item 4: terminal-band format (16,78,139)

[Checked results and remaining coverage](2026-12-18/PaperProofFromH3-Row4Grid1678139/LEDGER.md). No full-domain closure is claimed.


### Rectangular H3 item 4: paired catalog source-first pass

[Lean drafts, actual replay and remaining coverage](2026-12-18/PaperProofFromH3-Row4SourcePass193/LEDGER.md). No full-domain closure is claimed.
