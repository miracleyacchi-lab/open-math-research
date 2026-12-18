# Item 4: reverse-order assembly, common receiver tests, and exact Grassmann directions

Parent `87e38b3138f3f9a1e1a265094c21719f86f94aad`. No item 13 changes.

## Paired route
- **Lower:** Raw owner updates stay in the already fixed successor subspace. They preserve the prescribed full-spark projection while keeping the actual owner injective and its receiver projection onto at the same point as all seat-rank increments. The reverse chain uses the retained onto map at successive steps and records the exact cumulative rank. Its inputs are the actual fixed coefficient matrices and the slot capacities, not counts alone.
- **Upper:** With actual row and slot data from the same limiting space, full projected receiver rank gives literal `GridSpan`. The polynomial wrapper accepts independently specialized rank witnesses only after their matrices are identified as evaluations of polynomial matrices on the same raw parameter space. It chooses one point where all ranks and common denominators hold.
- **Pilot computational receipt (not a Lean/GridSpan certificate):** For `(15,66,118;R=593)`, a deterministic seed modulo 65521 verifies 213 nested adjugate kernel charts, 593 required coordinate pivots, and all 584 actual projected seat matrices, using one literal middle-factor matrix for all 15 receivers. Third-slot specializations are per receiver, not asserted jointly compatible. This verifies actual row ranks rather than only the number of available rows. The JSON was independently reproduced byte-for-byte. Neither the ranks of the 584 literal matrices nor their same-polynomial-family identification have yet been discharged in the top Lean theorem.
- **Modular lift:** A modular nonzero integer pivot gives the exact characteristic-zero kernel of the integer adjugate chart. A second pivot on the restriction to earlier tails gives the exact nested kernel and preserves the actual core combinations. This is the checked general implication; the external 584 specialized determinants are still not Lean certificates.

## CORE_FANS
Selected marked rows are represented in an explicit Grassmann graph chart. The checked Cramer model differentiates to its complementary projector on the true quotient jet. Under the actual ordered rank hypotheses the graph differential reaches every direction in its chart space. This is not yet a Lean theorem of dominance, a proof of the remaining 74 ordered witnesses, or a reserve-to-GridSpan result.

## Reproduction and direct dependencies
- Lower order: SplitSeed155 and SplitAffine155, then SplitAffineRank155, SplitActualStep155, SplitChain155. SplitAffine155 uses the verified SplitSeatRank153 from `PaperProofFromH3-Row4SplitAndCore/Split/`; SplitModLift155 uses NearRepRawSource153 from that packet's REP directory.
- Upper order: SplitReceiverLift154, SplitAssemble154, then SplitSlotGlue154 and SplitCommon154. Reuse SplitAddress153 from `PaperProofFromH3-Row4LiteralRows/Split/`, and SixOneCommonSurj140 and the pinned `2026-12-17/LeanWave98/EarlyCyclicHeads98.lean` and `2026-12-16/paper/LeanWave8/Checked/Packets/PacketStarQuot.lean` modules. 
- Core order: GraphProject154 then GraphSurj154 and SelectedGraph154; GraphChart154 then GraphModel154. Direct shared imports SmallWideCoreLift152 and SmallWideCoreChartJets153 are in `PaperProofFromH3-Row4SplitAndCore/Core/`.
- Each adjacent log is strict Lean and independent kernel replay; no extra axioms. The computational scripts are not dependencies of those theorems.
- Reproduce the pilot with Python and NumPy: run the previous packet's `Replay/replay_first_paired.py` on the pinned checkout, then `python3 Computational/paired_mod155.py PairedFirstExact153.json | cmp - Computational/PairedModulo155.json`. Products use int64 with explicit bounds.

[All 102 paired computational receipts, exact quotient and selected-pivot Lean lemmas, and local REP](../PaperProofFromH3-Row4PairedRankCatalog/README.md).
