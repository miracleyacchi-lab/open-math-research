# Actual Loewner normal equations: faithful RECT-H2 stage 6

Pinned source: 206ad431a75f4703acdeecdc1884b18822918bd3, Friedland/Workstreams/RECT-SHARED/2026-12-12/castling-exact-repair-and-unequal-floors/PROOF.md §3.1; canonical paper §5. Base 687b8e342131f08ca40d9382b4864569b5d75984.

LoewnerNormal.lean formalizes the actual transposed partial tangent and the three arm contractions, both node relations for evaluated slices, the diagonal relation, and the divided difference of the exact Laurent direction x^5-1/x. No rank is asserted for an arbitrary projected matrix. These equations are prerequisites for the moment projection and actual weighted evaluation basis.

Strict run #5 (48961936882) recorded all 11 previous modules kernel-checked with the allowed axioms, including all eight PathDimensions declarations. Run #6 is the separate FiniteDeformation check. New source candidate pending CI, not an unconditional H2 or official submission. Square files and desktop runner unchanged.
