# Rectangular Friedland H3: final Wave 27 checked increment

This records new formal results against the exact integer-grid target, not a full official solution. Lean 4.33.1 and the pinned Mathlib dependency used by the prior proof. Verify every packet's source manifest and follow its replay order. The initial Wave27 archive separately contains the four-row MultiOwner26 and Penultimate26 packets.

## Small first axes
- `Low/NineAllShort27`: `RectangularH3.SubmissionWave26.nine_all_short26` proves the entire strict short-third-axis region for first axis 9. The previously outstanding two geometry witnesses are combined in the checked theorem. Its independent kernel replay is recorded.
- `Low/Eleven13_15`, `Low/ElevenExactSix`, `Low/ElevenRosterClosed`, `Low/ElevenAllShort`: the seven remaining row-11 seeds are proved by actual packed integer-grid and shared split geometry, not by the search program. The final theorem `RectangularH3.SubmissionWave27.eleven_all_short27` proves all strict short-third-axis formats at first axis 11, and `eleven_all_keys27` closes the original 59-element short seed list. The independent endpoint replay is in `Low/ElevenAllShortKernel`.
- `Low/TenActual22`: 22 more actual ten-row short-grid endpoint proofs; the exact reduced ten-row roster is now 29→7 (see `Low/TenExactSeven`). Plus independent AOP constructions for both historic seven-row seeds. Generator sources are in `Low/SplitGenerator`. The original checked proofs are unchanged.
- `Research/Ten25_29`: two exact finite-field replays and a Fourier geometry bridge at the 10×25×29 format. They do not certify its Lean roster item. The smaller independent check uses ten 725-column blocks instead of a dense 7,250-column matrix.

## Upper middle first axes
- `Mid/Upper34First`: 962 rank-plateau endpoints and 1,321 actual triples are checked at the original critical rank using the generic Batch-to-GridSpan bridge and the constant-rank projection lemma. `Mid/Upper34Second` adds 9,665 distinct endpoints (12,429 same-rank formats), disjoint from the first packet after in-batch de-duplication. `Mid/Upper34Third` adds another 2,846 distinct endpoints (6,970 same-rank formats). With the fourth packet, 20,785 formats are covered by distinct verified route endpoints. The disjoint analytic top group adds 2,955, for 23,740 total. All first axes 13 through 18 are covered in this strip. The remaining specific atlas obligation is 550 plateau tops (1,986 formats), all at first axes 19 through 24. Compressed shards are authoritative, with byte-level source/binary hashes and extractor.

- `Mid/Upper35A13`: the entire a=13 branch of smallUpper35 is verified (35≤b≤64, 2L≤c+5, 3b<E, plus Strict). The concrete grid13 and span13 Lean theorems cover 2,530 formats, not the higher first axes of smallUpper35.

## Long third axis
- `Long/SteinerOptimal`: exact official residual equivalence after both all-head homogeneous and optimized mixed two-/three-plane gates, preserving the short obligation. The unpadded Skolem result proves an unbounded, strict long-axis family outside the four prior gates in all orientations; see the exact statement and verified premises in its proof log. Eight new modules independently replayed.
- `Long/UniformEvaluationRank`: a uniform polynomial evaluation-rank lower bound even over an arbitrarily correlated common cut-parameter list. This checks a constituent inequality, not arbitrary global owner gluing or all of largeFirst.

- `Long/NormalizedCutFrame`: shared polynomial variables are embedded into the genuine common function space and the cut coordinates descend using one proved frame. No global owner selection conclusion is asserted.

## Open
The whole official long-axis region, remaining small-row short cases, some middle-region endpoints and the full official checker audit are not closed by the results above. Individual compilation and recorded partial independent replays are distinguished from a fresh complete dependency-closure verification.

The separate `Integration/SmallLower` modules check the exact equivalence
between the official H3 and the original paper proof interface without
its already discharged `smallLower` field. They make no claim that the
other twelve fields are all open, or that they have all been solved.

`Low/ArcCritical27` removes the original quotient lower bound in the
physical multi-owner fan construction under the displayed plan and
critical-rank inequality. For the remainder (m-1), it covers
(m\ge3) and (m\not\equiv2\pmod3) without a quotient restriction.

`Low/TwelveSplitRoutes` records 59 independently type-checked
decorated split-route proofs. It is deliberately labelled separately
from a checked aggregate `GridSpan` or a shortened twelve-row
roster, unless a later explicit terminal packet supplies those links.
