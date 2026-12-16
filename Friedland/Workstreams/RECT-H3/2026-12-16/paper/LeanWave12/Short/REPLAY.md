# Rectangular H3 short third axis, first axis 7

Dependencies: verified Wave10 and Wave11 modules (including CriticalLiftG59,
ShortFive, Short456, ReducedRows, ReducedPartsRows, FastParts, KernelBool).
Use pinned Lean 4.33.1 and Mathlib, -j1 -M3072, and warningsAsErrors.

- ShortSevenArithmetic.lean: direct formula's critical first seed, all nine
  residual pairs beyond b≤8 (the previously verified range).
- ShortSevenExact.lean: exact characterization, including attainment of
  every pair, kernel reduction on the bounded arithmetic domain.
- ShortSevenLift.lean: reduction to the nine listed exact GridSpan
  hypotheses; no enumeration of all larger b.
- ShortSevenGate.lean: four of these routed via cyclic symbolic matching;
  exact integer side conditions checked. The remaining triples are
  (7,11,12;r33), (7,11,14;r36), (7,12,14;r38), (7,39,40;r130),
  and (7,70,72;r240).
- For each actual seed certified here: module order Base, Cache, Transpose,
  Slice0 onward, FinalCached. The Bool proof is ordinary kernel Eq.refl
  on each exact F2 check. No native_decide or extra trusted axiom.
- short_first_le_seven_after_matching (when checked): all first axes
  4..7, conditional only on SevenMatchingRoute and two named perfect seeds.
- These checked proofs are about the prescribed bounded integer grid
  for the actual tangent map. Search logs and deterministic regeneration
  are not accepted as substitutes for checked certificate modules.

Generate the Lean certificate inputs from the JSON witness files using
quotient_render11.py as in Wave11, then split_certs.py for the Base,
and assemble11.py for eight-row Slice and FinalCached modules.
The Base adds import KernelBool and uses kernel_bool_refl instead of rfl once.
Run replay with tags such as 7_11_12. Other generated baseline Chunk files
are not imported by FinalCached.

Final Wave12 verification: the 3 small F2 seeds, ShortSevenTwoSeeds and
ShortSevenWithMatching all checked. ShortSevenWithMatching imports the
verified shared-factor matching proof in MatchingSliceGlue. The unconditional
matching theorem closes the four seeds at b=18,21,24,27.
The final formal implication short_first_le_seven_of_two_perfect_seeds
has only the two GridSpan inputs (7,39,40;130) and (7,70,72;240).
GF(3) witnesses for those seeds are separate external checks and not Lean
theorems in this snapshot. It is not an unconditional a=7 result.

Unconditional checked region: the theorem short_first_le_seven_off_two_tails
uses ShortBoundedWidth (the same exact plateau propagation, whose seed
now need only match the target parity and lie at or below the target
width). It proves the prescribed GridSpan for all strict H3 dimensions
with a≤7 and c≤L except, for a=7 alone, the two explicit possible
residual tails:
  - c = b+1, b odd and b≥39;
  - c = b+2, b even and b≥70.
It uses only the proved a≤6 theorem, the three proved a7 small certificates,
and actual shared-factor matching. No GF(3) hypothesis or external
certificate is used in this unconditional complement theorem.
