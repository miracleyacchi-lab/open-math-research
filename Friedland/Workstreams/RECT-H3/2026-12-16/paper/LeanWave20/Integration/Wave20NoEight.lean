import Wave20WideResidual
import PencilWideSmall
import Wave20EightShort

namespace RectangularH3.SubmissionWave20
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17 SubmissionWave18
  SubmissionWave19 ShortPencil

structure SmallNoEight20 : Prop where
  s39 : ShortSeed39
  s70 : ShortSeed70
  s9 : SeedList 9 (Wide.remaining 9 remaining9)
  s10 : SeedList 10 (Wide.remaining 10 remaining10)
  s11 : SeedList 11 ShortBands.remaining_11_11_19
  s12 : SeedList 12 (Wide.remaining 12 residual12)

theorem no_eight_twenty_exact : Wide.SmallRemaining ↔ SmallNoEight20 := by
  constructor
  · intro h
    exact ⟨h.s39,h.s70,h.s9,h.s10,h.s11,h.s12⟩
  · intro h
    exact ⟨h.s39,h.s70,SubmissionWave16.discharge_8_33_34,h.s9,h.s10,h.s11,h.s12⟩

theorem official_target_iff_no_eight20 :
    H3Exact ↔ (SmallNoEight20 ∧ Wide.NarrowRemaining 12 ∧ NearAfterPencil20 ∧ LongAfterPencil20) :=
  official_target_iff_pencil20 ((small_exact_twenty.trans Wide.small_iff).trans no_eight_twenty_exact)

#print axioms no_eight_twenty_exact
#print axioms official_target_iff_no_eight20
end RectangularH3.SubmissionWave20
