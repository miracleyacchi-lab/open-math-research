import Wave23SmallExact
import TenEvenFour23

namespace RectangularH3.SubmissionWave23
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17
  SubmissionWave18 SubmissionWave19 SubmissionWave20 SubmissionWave21 SubmissionWave22
  ShortPlateau ShortPencil

structure ShortRosters23 (n9 n10 n11 n12 : List (ℕ×ℕ)) : Prop where
  s39 : ShortSeed39
  s70 : ShortSeed70
  s9 : SeedList 9 n9
  s10 : SeedList 10 n10
  s11 : SeedList 11 n11
  s12 : SeedList 12 n12

theorem short_rosters_congr23 {a9 a10 a11 a12 z9 z10 z11 z12 : List (ℕ×ℕ)}
    (h9 : SeedList 9 a9 ↔ SeedList 9 z9)
    (h10 : SeedList 10 a10 ↔ SeedList 10 z10)
    (h11 : SeedList 11 a11 ↔ SeedList 11 z11)
    (h12 : SeedList 12 a12 ↔ SeedList 12 z12) :
    ShortRosters23 a9 a10 a11 a12 ↔ ShortRosters23 z9 z10 z11 z12 := by
  constructor
  · intro h
    exact ⟨h.s39,h.s70,h9.mp h.s9,h10.mp h.s10,h11.mp h.s11,h12.mp h.s12⟩
  · intro h
    exact ⟨h.s39,h.s70,h9.mpr h.s9,h10.mpr h.s10,h11.mpr h.s11,h12.mpr h.s12⟩

theorem small_rosters_iff23 :
    SmallRefined23 ↔ ShortRosters23 nine_final_list23 ten_final_list21 eleven_final_list23 twelve_final_list23 := by
  constructor <;> intro h
  · exact ⟨h.s39,h.s70,h.s9,h.s10,h.s11,h.s12⟩
  · exact ⟨h.s39,h.s70,h.s9,h.s10,h.s11,h.s12⟩

abbrev CurrentShort23 :=
  ShortRosters23 nine_final_list23 after_10_10_1_3_4 eleven_final_list23 twelve_final_list23

theorem small_current_iff23 : SmallRefined23 ↔ CurrentShort23 :=
  small_rosters_iff23.trans (short_rosters_congr23 Iff.rfl ten_fourth_key Iff.rfl Iff.rfl)

theorem with_current_short23 {N P Q : Prop}
    (h : H3Exact ↔ (SmallRefined23 ∧ N ∧ P ∧ Q)) :
    H3Exact ↔ (CurrentShort23 ∧ N ∧ P ∧ Q) := by
  rw [h,small_current_iff23]

theorem official_target_iff_current_short23 :
    H3Exact ↔ (CurrentShort23 ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22) :=
  with_current_short23 official_target_iff_small23

#print axioms official_target_iff_current_short23
end RectangularH3.SubmissionWave23
