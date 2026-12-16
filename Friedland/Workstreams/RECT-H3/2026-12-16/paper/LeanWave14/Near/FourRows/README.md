# Wave 14: complete first-gap Lean proof with four rows

The fully checked final entry point is MixedFirstGap.a4_first_gap:
for every natural b≥4, GridSpan 4 b (b+3) (expected 4 b (b+3)).
All three residue classes and both parities are covered. This is the entire
first gap c=b+3 at a=4, not the whole rectangular H3 theorem.

RectFirstGap.b_mod_two_first_gap proves the literal integer-grid theorem
GridSpan 4 (3*q+2) (3*q+2+3) (2*(3*q+2)+1) for all natural q, with
no finite enumeration and both parities. The allowed H3 range restricts this to
b≥5. All actual tangent and integer-grid transfers are part of the proof.

The q+1 regular receiving labels may include the chart's dependent spare.
RectArbitrarySpare transports each local witness by a full J-label permutation
and proves the original common zero-sum chart still realizes its literal
middle rows. RawChartAnnihilator intersects the rank tests on that single
chart with H and middle spanning before constructing the actual tangent proof.

MixedSlope, ComboMark, and ComboConormal are checked preparations for the
b≡1 residue: a common exact spare slope avoids both doubly corrected Cauchy
determinants, and an injective combined-mark test supplies genuine G conormal
elimination. The joint mixed-rank witness is in MixedJointChart; MixedFirstGap installs
its actual tangent construction and the official expected-rank arithmetic.

Replay: Lean 4.33.1, pinned mathlib, Wave 13 snapshot plus prior transitive
imports, module by module in the order listed in MODULES, with
lean -j1 -M3072 -DwarningAsError=true -o MODULE.olean MODULE.lean.
Each reported entry point uses standard axioms only.

FirstGapRank.a4_first_gap_rank verifies b>0 implies expected 4 b (b+3)
=2*b+1. FirstGapRank.a4_first_gap_partial supplies the official expected
rank at b≥4 with b mod 3 equal to 0 or 2. The Wave 13 b≡0 theorem is reused
unchanged. The residue b≡1 is handled by MixedFirstGap.b_mod_one_first_gap.
ComboAnchor verifies actual integer GridSpan conditional on the shared mixed
mark rank open, allowing nonpure third marks. ComboReindex transports that
rank open from the matching abstract coordinate chart. No numerical
approximation is needed to pick the common spare slope.
MixedThirdWitness verifies the actual third-mark rows for b≡1, including the
dependent spare killing the extra coordinate and the remaining square Cauchy
system. The joint 0/1 rank with the extra mixed mark is separate.
MixedPairWitness.mixed_pair_local also verifies the actual 0/1 mixed mark
rank elimination for any two invertible double-corrected Cauchy blocks.
The algebra uses one fixed solution and the exact shared spare row, not
an infinitesimal limit.
