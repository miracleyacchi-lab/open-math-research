import X2ActualExchangeSets0245

namespace RectangularH3.X2
open RectangularH3.X1

variable {G : Type*} {B : G→Type*} [Fintype G] [DecidableEq G]
variable [∀u,Fintype (B u)] [DecidableEq (rawBasic0134 (B:=B))]

/-- Address an arbitrary box point using only original eligible labels. -/
theorem actual_subset_with_counts1237
    (roster : Finset (rawBasic0134 (B:=B))) (x : G→ℕ)
    (h : ∀ u, x u≤ownerCounts0113 Sigma.fst roster u) :
    ∃ s : Finset (rawBasic0134 (B:=B)), s⊆roster ∧ ownerCounts0113 Sigma.fst s=x := by
  classical
  have hb (u : G) : x u≤(actualBasicFibre0245 roster u).card := by
    rw [card_actual_basic_fibre0245]
    exact h u
  choose c hc hcard using fun u => Finset.exists_subset_card_eq (hb u)
  let s := packBasicSelections0203 c
  refine ⟨s,?_,?_⟩
  · rw [← pack_actual_basic_fibres0245 roster]
    exact Finset.sigma_mono le_rfl hc
  · funext u
    rw [← card_actual_basic_fibre0245]
    have he : actualBasicFibre0245 s u=c u := by
      change actualBasicFibre0245 (packBasicSelections0203 c) u = c u
      ext b
      rw [actualBasicFibre0245,Finset.mem_filter,packBasicSelections0203,Finset.mem_sigma]
      simp only [Finset.mem_univ,true_and]
    rw [he,hcard u]

#print axioms actual_subset_with_counts1237
end RectangularH3.X2
