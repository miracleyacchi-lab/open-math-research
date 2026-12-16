import H3ShortSeven24

namespace RectangularH3.SubmissionWave25
open SubmissionWave24 SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17
  SubmissionWave18 SubmissionWave19 SubmissionWave20 SubmissionWave21 SubmissionWave22
  SubmissionWave23 ShortPlateau ShortPencil

structure ShortLists25 (n9 n10 n11 n12 : List (ℕ×ℕ)) : Prop where
  s9 : SeedList 9 n9
  s10 : SeedList 10 n10
  s11 : SeedList 11 n11
  s12 : SeedList 12 n12

theorem short_lists_iff25 (h70 : ShortSeed70) {n9 n10 n11 n12 : List (ℕ×ℕ)}
    (h9 : SeedList 9 nine_final_list23 ↔ SeedList 9 n9)
    (h10 : SeedList 10 ten_final_list21 ↔ SeedList 10 n10)
    (h11 : SeedList 11 eleven_final_list23 ↔ SeedList 11 n11)
    (h12 : SeedList 12 twelve_final_list23 ↔ SeedList 12 n12) :
    SmallNoSeven39 ↔ ShortLists25 n9 n10 n11 n12 := by
  constructor
  · intro h
    exact ⟨h9.mp h.s9,h10.mp h.s10,h11.mp h.s11,h12.mp h.s12⟩
  · intro h
    exact ⟨h70,h9.mpr h.s9,h10.mpr h.s10,h11.mpr h.s11,h12.mpr h.s12⟩

theorem with_short_lists25 {N P Q : Prop}
    (h : H3Exact ↔ (SmallNoSeven39 ∧ N ∧ P ∧ Q)) (h70 : ShortSeed70)
    {n9 n10 n11 n12 : List (ℕ×ℕ)}
    (h9 : SeedList 9 nine_final_list23 ↔ SeedList 9 n9)
    (h10 : SeedList 10 ten_final_list21 ↔ SeedList 10 n10)
    (h11 : SeedList 11 eleven_final_list23 ↔ SeedList 11 n11)
    (h12 : SeedList 12 twelve_final_list23 ↔ SeedList 12 n12) :
    H3Exact ↔ (ShortLists25 n9 n10 n11 n12 ∧ N ∧ P ∧ Q) := by
  rw [h,short_lists_iff25 h70 h9 h10 h11 h12]

#print axioms with_short_lists25
end RectangularH3.SubmissionWave25
