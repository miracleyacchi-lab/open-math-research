import Early32Lift
import ShortSmallRoster28
import ShortA10Drop92W29
import ShortA12Drop69W29

namespace RectangularH3.SubmissionWave32
open SubmissionWave21 SubmissionWave22 SubmissionWave26 SubmissionWave27
  SubmissionWave28 SubmissionWave29 ShortPencil

/-- The short entries are (second axis, third axis minus second axis).
This equivalence does not prove the five remaining grid witnesses. -/
theorem small_refined_iff_five32 :
    SmallRefined21 ↔ ShortTenTwelve27 [(133,3),(154,1)] [(89,6),(120,4),(139,2)] := by
  rw [← ten_after_92_exact29, ← twelve_after_69_exact29]
  exact small_refined_iff_current_rosters28.trans (and_congr
    (ten_after_14_iff27.symm.trans ten_after_92_iff29)
    (twelve_roster_iff27.symm.trans twelve_after_69_iff29))

abbrev ShortFive32 := ShortTenTwelve27 [(133,3),(154,1)] [(89,6),(120,4),(139,2)]

/-- An independently checkable join. No wing import is needed. -/
theorem official_short_directed32 :
    H3Exact ↔ (ShortFive32 ∧ NarrowMinimal26 DirectedGeneral31 12 ∧
      NearMinimal26 DirectedGeneral31 ∧ LongMinimal26 DirectedGeneral31) :=
  official_target_iff_directed31.trans (and_congr small_refined_iff_five32 Iff.rfl)

/-- Instantiable with any grid theorem, e.g. wing_gate_grid31. -/
theorem official_short_extra32 {G : ℕ → ℕ → ℕ → Prop} (sound : Pointwise32 G) :
    H3Exact ↔ (ShortFive32 ∧ NarrowMinimal26 (Gate32 G) 12 ∧
      NearMinimal26 (Gate32 G) ∧ LongMinimal26 (Gate32 G)) :=
  official_with_plateau32 sound small_refined_iff_five32

theorem official_short_plateau32 :
    H3Exact ↔ (ShortFive32 ∧ NarrowMinimal26 Plain32 12 ∧
      NearMinimal26 Plain32 ∧ LongMinimal26 Plain32) :=
  official_directed_plateau32.trans (and_congr small_refined_iff_five32 Iff.rfl)

#print axioms official_short_directed32
#print axioms official_short_plateau32
end RectangularH3.SubmissionWave32
