# Item 4: literal split-ladder rows and exact rank-one quotient derivative

This supplement freezes only strict Lean and independently kernel-verified source. Parent: `205f65ea752ee8f2eae2b5d5bf0e13e5c6375616`.

- SPLIT_LADDER: `CoreRows153` puts the normalized core derivative in the same genuine `splitActual` space as the tail rows. `TailLift153` projects the same core combination and extracts the earlier-tail unit row, without independently changing the receiver's middle vector.
- `SplitAddress153` uses one address/velocity assignment for all labels, and the ordinary front persists in that same geometry. `SplitPivots153` constructs the kernel charges from checked full-spark pivot data using the existing complementary-matrix lemmas. It does not posit a fresh kernel coefficient witness for each receiving row.
- CORE_FANS: `core_literal_exact_derivative153` directly applies the exact quotient curve construction to true rank-one factor paths. The quotient persists on a neighborhood with the exact moving radial kernel. This statement is not a Grassmann submersion or dominance proof.

## Replay
First compile the previous packet's Mathlib dependencies. Within Split, compile TailLift153 and CoreSecants153 before CoreRows153, then SplitAddress153, then SplitPivots153. TailLift imports the fixed `2026-12-16/paper/LeanWave3/Packet/PacketReceiver.lean`; SplitPivots imports fixed `2026-12-17/LeanWave97/EarlyPacketLadder97.lean`. LiteralJets imports FactorCurve153 and RealizedJets153 from the parent. See receipts for each strict build and independent kernel run.

The remaining paired step is to integrate these actual rows with receiver-by-receiver reverse conditioning on one common raw configuration and apply `grid_of_splitActual`. The first paired `GridSpan`, the entire fourth field, and the other 74 CORE_FANS witnesses are not proved here. No item 13 changes.

[Verified reverse assembly, common receiver tests and Grassmann chart](../PaperProofFromH3-Row4RankAssembly/README.md).
