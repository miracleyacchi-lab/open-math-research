import Wave17NineFinal
import ShortSeed9_18_19FinalCached

namespace RectangularH3.SubmissionWave19
open SubmissionWave15 SubmissionWave16 SubmissionWave17

def remaining9 := NineFinal.outstanding9.filter (fun j => decide (j≠(18,1)))

theorem nine18_seed : GridSpan 9 18 19 (expected 9 18 19) :=
  QuotientBinary.seed_9_18_19

theorem nine18_exact : SeedList 9 NineFinal.outstanding9 ↔ SeedList 9 remaining9 := by
  constructor
  · intro h b u hm
    exact h b u (List.mem_filter.mp hm).1
  · intro h b u hm
    by_cases hkey : (b,u)=(18,1)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hkey
      exact nine18_seed
    · exact h b u (List.mem_filter.mpr ⟨hm,decide_eq_true hkey⟩)

theorem nine_first_wide {b : ℕ} (hb : 9≤b)
    (hw : (b%2=0 ∧ b<104) ∨ (b%2=1 ∧ b<51)) :
    GridSpan 9 b (b+1) (expected 9 b (b+1)) := by
  have hs : Strict 9 b (b+1) :=
    ShortPlateau.short_strict_of_gap (by decide) hb (by decide) (by decide)
  apply short9_noBase hs (by unfold L; omega)
  intro v hv hp hm
  rw [show b+1-b=1 by omega] at hm ⊢
  by_cases hk : (v,1) ∈ NineFinal.checked9
  · exact NineFinal.checked9_grid _ _ hk
  by_cases h2 : v=18
  · subst v; exact nine18_seed
  have hrest : (v,1) ∈ remaining9 := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨hm,decide_eq_true hk⟩,decide_eq_true ?_⟩
    intro h; exact h2 (Prod.mk.inj h).1
  have hc : remaining9.all (fun j => decide (j.2=1 → j.1=104 ∨ j.1=51)) = true :=
    by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp hc _ hrest) rfl
  omega

theorem remaining9_count : remaining9.length=11 := by decide +kernel

#print axioms nine18_seed
#print axioms nine18_exact
#print axioms nine_first_wide
#print axioms remaining9_count
end RectangularH3.SubmissionWave19
