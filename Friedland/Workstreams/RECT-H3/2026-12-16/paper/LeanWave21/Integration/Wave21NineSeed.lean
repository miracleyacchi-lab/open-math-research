import Wave19Nine
import ShortSeed9_18_21FinalCached
import FirstAxis9Filtered

namespace RectangularH3.SubmissionWave21
open SubmissionWave15 SubmissionWave16 SubmissionWave17 SubmissionWave19

theorem nine18gap3_grid : GridSpan 9 18 21 (expected 9 18 21) :=
  QuotientBinary.seed_9_18_21

theorem nine_even_gap3 {b : ℕ} (hb : 9≤b) (he : b%2=0) :
    GridSpan 9 b (b+3) (expected 9 b (b+3)) := by
  have hs : Strict 9 b (b+3) :=
    ShortPlateau.short_strict_of_gap (by decide) hb (by decide) (by decide)
  apply short9_noBase hs (by unfold L;omega)
  intro v hv hp hm
  rw [show b+3-b=3 by omega] at hm ⊢
  have hc : (residual9.drop 4).all (fun j => decide (j.1%2=0 → j.2=3 → j.1=18))=true :=
    by decide +kernel
  have hv18 := of_decide_eq_true (List.all_eq_true.mp hc _ hm) (hp.trans he) rfl
  change v=18 at hv18
  subst v
  exact nine18gap3_grid

theorem short9_through_18 {b c : ℕ} (hS : Strict 9 b c) (hb : b≤18) (hc : c≤L 9 b) :
    GridSpan 9 b c (expected 9 b c) := by
  apply short9_noBase hS hc
  intro v hv hp hm
  by_cases hk : (v,c-b)∈NineFinal.checked9
  · exact NineFinal.checked9_grid _ _ hk
  have hrest : (v,c-b)∈NineFinal.outstanding9 :=
    List.mem_filter.mpr ⟨hm,decide_eq_true hk⟩
  have hAll : NineFinal.outstanding9.all
      (fun j => decide (j.1≤18 → j=(18,1) ∨ j=(18,3)))=true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp hAll _ hrest) (by omega : v≤18) with h|h
  · obtain ⟨rfl,hu⟩ := Prod.mk.inj h
    rw [hu]; exact nine18_seed
  · obtain ⟨rfl,hu⟩ := Prod.mk.inj h
    rw [hu]; exact nine18gap3_grid

#print axioms nine18gap3_grid
#print axioms nine_even_gap3
#print axioms short9_through_18
end RectangularH3.SubmissionWave21
