# Item 4: reverse conditioning and the CORE_FANS quotient bridge

This packet affects `smallWide` only; it is not a proof of that field or of rectangular H3.

## Paired NEAR12
- At one owner step, hold the actual successor quotient fixed and correct the owner inside the successor subspace. Surjectivity to the receiver quotient lets that correction realize an arbitrary projected owner map. Independent fixed coefficient lists and slot capacities then give exactly their rank increments in all existing receiver slot quotients at one choice of owner. No coefficient list or owner is chosen again independently for its successive slots.
- A tail combination basis supported on its core is independent from distinct unit coefficients outside that core. These verified coefficient lists feed the receiver rank step without replacing the combinations by unit vectors.
- Exact divided-difference identities and limits, and a common two-parameter extraction from actual tangent rows, are verified. The center-local version requires the slope inequality only within a packet, avoiding a false separation requirement on different packets. The resulting tail-row lemma places the normalized earlier-tail or core aggregate inside the same genuine tangent limit, once its actual marked-kernel coefficients are supplied. These modules still need the concrete simultaneous substitution of the whole set of prescribed core and tail rows and the reverse iteration on the same marks.
- For the first archived paired case `(15,66,118;R=593)`, all 15 receiver seat summaries pass in Lean. At the exact replay seating, the extra guard of §3 is not satisfied; the §4 successor capacity margin is at least 12. This is arithmetic and incidence data, not a completed integer-grid proof. The other 101 paired receipts are not counted here.

## CORE_FANS
- From the trace-dual gauge equations, derive the two ordered-cotangent row restrictions using the literal radial basis. Differentiating its quotient equations yields the actual product-variation trace pairing. Independent radial columns allow any true factor velocity to admit a compatible quotient derivative.
- Every compatible quotient jet is realized by an exact polynomial quotient section along a polynomial radial curve, with `HasDerivAt` proved in Lean. This uses the adjugate, not a postulated quotient derivative. The rank-one factor curve has the actual prescribed product derivative. Along the resulting neighborhood, the quotient stays surjective and its kernel is exactly the span of independent moving radial columns. The full Grassmann dominance and application to the whole catalog are separate.
- The first distinct-block and diagonal witnesses remain the only 2 of 76 concrete checks counted here. The global use of these equations still requires the appropriate rank certificates, Grassmann differential and dominance connection and the reserve-to-GridSpan step.

## REP
The verified raw source chart obtains both target kernels from the same physical owner, then aligns the source marks by an invertible change of owner coordinates. It preserves the physical owner span, identifies the full-target coefficient kernel, and enforces the secondary Cauchy annihilation. The chart assumes its pivot and completion determinants are nonzero; the full shared-family rank and relabeling witnesses remain to be connected.

## Pinned dependencies and replay
- Parent `d70e3a1961c260edca44d1efea19aba51a3bd14b`.
- SplitReverse imports `2026-12-18/PaperProofFromH3-FieldAuditAndSections/Checked/SixOneCommonSurj140.lean`; then compile SplitReceiverStep and SplitSeatRank in that order. SplitSupport and SplitPilotCounts only import Mathlib.
- LaurentSecant imports the previously verified `2026-12-16/paper/LeanWave3/Packet/PacketDifference.lean`. TailSecants and SplitActual import LaurentSecant; SplitActual also imports `2026-12-16/paper/LeanWave3/Packet/PacketPlain.lean`; SplitLocal depends on SplitActual; TailRows imports SplitLocal and TailSecants.
- In CORE_FANS use SmallWideCoreKernel149 and SmallWideCoreVariations149 from `PaperProofFromH3-Row4Only/Checked/`, then Normalization152, Tangent152, Lift152. ChartJets153 separately imports SmallWideCoreChartOpen151 from `PaperProofFromH3-Row4PlainAndShared/Core/`. FactorCurve153 and RealizedJets153 import ChartJets153. See [the normalization argument](Core/CORE-NORMALIZATION152.md).
- NearRepRawSource153 imports Mathlib only.
- Run each strict Lean check and independent `leanchecker -v MODULE` with the pinned Mathlib; see the exact commands and exit receipts next to sources.
- For the pilot, from this directory run `python3 Replay/replay_first_paired.py /path/to/checkout > PairedFirstExact153.json`, then `sha256sum -c Replay/PILOT_SHA256` and `python3 Replay/verify_pilot_lean_data.py PairedFirstExact153.json Split/SplitPilotCounts153.lean`. The Lean proofs do not trust either script.

[Verified literal split-ladder rows and exact rank-one quotient derivative](../PaperProofFromH3-Row4LiteralRows/README.md).
