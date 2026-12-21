# Verification map

The Lean sources below contain the exact declarations, bound argument types and namespaces. A pass means both compiler/audit and independent checker accepted the new declaration. The only allowed axioms in the accepted mathematical endpoints are propext, Classical.choice, Quot.sound; no excluded axiom or proof by native external decision was used.

| Scope | Declaration file with complete types | Receipt |
|---|---|---|
| Actual latest official A17 fourth | [OfficialAfterThirdWingA17Fourth1015.lean](Verified/ThirdWing/OfficialAfterThirdWingA17Fourth1015.lean), [the three actual GridSpan inputs](Verified/ThirdWing/ThirdWingThinA17Part03.lean) | [strict/audit](Verified/ThirdWing/OfficialAfterThirdWingA17Fourth1015.strict.log), [independent](Verified/ThirdWing/OfficialAfterThirdWingA17Fourth1015.kernel.log) |
| High + DirectFour + A5≥40 on that separate route | [official consumer](Verified/A5ThinB/OfficialHighAfterDirectFourA5ThinB1015/OfficialHighAfterDirectFourA5ThinB1015.lean), [exact GridSpan input](Verified/A5ThinB/A5ActualWidthThinB1015/A5ActualWidthThinB1015.lean) | [accepted consumer receipt](Verified/A5ThinB/OfficialHighAfterDirectFourA5ThinB1015/receipt.json) |
| Proposed latest high actual consumer | [source](Diagnostic/LatestHigh/OfficialHighAfterD21015.lean) | [interpreter memory failure, not a receipt](Diagnostic/LatestHigh/strict.log) |
| Generic stage absorption/order/aggregation | [five exact theorem types](Verified/StageCompose/OfficialStageCompose1015.lean) | [accepted receipt](Verified/StageCompose/receipt.json) |
| Small deficit after D2 | [latest live+Cap](Verified/Case3aRemaining/Case3aRemainingAfterD21015/Case3aRemainingAfterD21015.lean), [integer tail-width iff](Verified/Case3aRemaining/Case3aTailWidth1015/Case3aTailWidth1015.lean) | receipts next to both sources; not GridSpan |
| G29 up to 392, same physical bank | [actual boundary](Verified/G29/G29Temporal01LActual392Joined.lean), [actual Padé moments](Verified/G29/G29Small01LeftPolyPrefix392.lean) | [22 raw acceptances](Replay/G29/ACCEPTANCE.tsv) |
| HIGHER the literal derivative | [border jet](Verified/Higher/HigherLiteralBorderJet1015.lean), [actual word](Verified/Higher/HigherActualWordFlagJet1015.lean), [proper support only](Verified/Higher/HigherSqrtProperSupport1015.lean) | [sources, compiler and checker output](Verified/Higher/), [remaining geometric inputs](Replay/Higher/REMAINING.ja.md) |
| BAND explicit residual hA and hPair, fresh hF | [hA remainder](Verified/Band/BandWindow0HAResidualAfterPrefix8_1015.lean), [hPair iff](Verified/Band/BandPairActualResidual1015.lean), [two hF identities](Verified/Band/BandWindow1FreshFreeIdentity1015.lean) | [strict/independent next to each source](Verified/Band/) |

| D9 one real 18×18 colour; no regional theorem | [physical coefficients](Verified/D9/Case3aD9Chart1015.lean), [colour 0](Verified/D9/Case3aD9Color0Cert1015.lean) | [independent](Verified/D9/Case3aD9Color0Cert1015.kernel), [pending colours and generator](Replay/D9/) |

Source-only pending A5≥29 and G29→424 are not accepted proofs. The 10:15 base f=2 and all earlier accepted files are unchanged. This directory does not contain either an unconditional proof of final H3 or a submission.

Late D9 pass (conditional): [23-block actual consumer and its exact single argument](Verified/D9/Case3aD9Actual1015.lean), [strict](Verified/D9/Case3aD9Actual1015.strict), [independent](Verified/D9/Case3aD9Actual1015.kernel). Consume the full-colour injectivity only after colours 1–9 pass. The Pending/D9 copy of the earlier actual consumer is superseded by this file.
