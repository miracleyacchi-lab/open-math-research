import AllNineTwoThree24
import OrbitGridNineTriple25

namespace RectangularH3.SubmissionWave25
open SubmissionWave15 SubmissionWave16 SubmissionWave17 SubmissionWave19
  SubmissionWave21 SubmissionWave23 SubmissionWave24 CyclicMultiBlock24

/-- Ordered terminal list for the nine-row reduction. -/
def nineTwo25 : List (ℕ × ℕ) := [(25,4), (51,1)]

theorem nineTwo25_iff : SeedList 9 nine54 ↔ SeedList 9 nineTwo25 := by
  have h : dropKey (dropKey (dropKey nine54 104 1) 143 4) 198 2 = nineTwo25 :=
    by decide +kernel
  rw [← h]
  exact (seed_list_drop_iff grid_9_104_105).trans
    ((seed_list_drop_iff grid_9_143_147).trans (seed_list_drop_iff grid_9_198_200))

theorem nineTwo25_iff23 : SeedList 9 nine_final_list23 ↔ SeedList 9 nineTwo25 :=
  nine_final_iff23b.trans (nine54_iff.trans nineTwo25_iff)

theorem nineTwo25_literal :
    SeedList 9 nineTwo25 ↔
      (GridSpan 9 25 29 (expected 9 25 29) ∧ GridSpan 9 51 52 (expected 9 51 52)) := by
  constructor
  · intro h
    exact ⟨h 25 4 (by decide),h 51 1 (by decide)⟩
  · rintro ⟨h25,h51⟩ b u hm
    simp only [nineTwo25,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h25
    · exact h51

private theorem even_keys :
    NineFinal.outstanding9.all (fun j => decide (j.1%2=0 →
      j=(18,1) ∨ j=(18,3) ∨ j=(104,1) ∨ j=(198,2)))=true := by decide +kernel

/-- All even second widths with a=9 on the entire short side, no seed hypotheses. -/
theorem nine_even_short25 {b c : ℕ} (hs : Strict 9 b c) (hc : c ≤ L 9 b) (he : b%2=0) :
    GridSpan 9 b c (expected 9 b c) := by
  apply short9_noBase hs hc
  intro v _ hp hm
  by_cases hk : (v,c-b) ∈ NineFinal.checked9
  · exact NineFinal.checked9_grid _ _ hk
  have hrest : (v,c-b) ∈ NineFinal.outstanding9 :=
    List.mem_filter.mpr ⟨hm,decide_eq_true hk⟩
  rcases of_decide_eq_true (List.all_eq_true.mp even_keys _ hrest) (hp.trans he)
    with h|h|h|h
  · obtain ⟨rfl,hu⟩ := Prod.mk.inj h
    rw [hu]; exact nine18_seed
  · obtain ⟨rfl,hu⟩ := Prod.mk.inj h
    rw [hu]; exact nine18gap3_grid
  · obtain ⟨rfl,hu⟩ := Prod.mk.inj h
    rw [hu]; exact grid_9_104_105
  · obtain ⟨rfl,hu⟩ := Prod.mk.inj h
    rw [hu]; exact grid_9_198_200

theorem nine_all_gap2_25 {b : ℕ} (hb : 9 ≤ b) :
    GridSpan 9 b (b+2) (expected 9 b (b+2)) := by
  by_cases he : b%2=0
  · exact nine_even_short25
      (ShortPlateau.short_strict_of_gap (by decide) hb (by decide) (by decide))
      (by unfold L; omega) he
  exact nine_odd_gap_two_all24 b hb (by omega)

theorem nine_odd_gap4_iff25 : NineOddBand 4 ↔ GridSpan 9 25 29 (expected 9 25 29) :=
  nine_odd_gap4_two_seeds.trans (and_iff_left grid_9_143_147)

#print axioms nineTwo25_iff23
#print axioms nineTwo25_literal
#print axioms nine_even_short25
#print axioms nine_all_gap2_25
#print axioms nine_odd_gap4_iff25

end RectangularH3.SubmissionWave25
