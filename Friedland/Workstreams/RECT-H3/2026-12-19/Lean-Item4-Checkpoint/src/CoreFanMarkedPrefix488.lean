import CoreFanActualCoefficientExchange482

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

/-- The prefix in the original mark type; beyond the last mark it saturates. -/
def originalMarkedPrefix488 (r i : ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun j => j.val < i

theorem original_marked_prefix_card488 {r i : ℕ} (h : i≤r) :
    (originalMarkedPrefix488 r i).card=i := by
  have he : originalMarkedPrefix488 r i =
      Finset.univ.map (Fin.castLEEmb h) := by
    ext j
    simp only [originalMarkedPrefix488,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro hj
      exact ⟨⟨j.val,hj⟩,rfl⟩
    · rintro ⟨k,hk⟩
      exact (congrArg Fin.val hk) ▸ k.isLt
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem original_marked_prefix_succ488 {r i : ℕ} (h : i<r) :
    originalMarkedPrefix488 r (i+1)=insert ⟨i,h⟩ (originalMarkedPrefix488 r i) := by
  ext j
  simp only [originalMarkedPrefix488,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  have hval : j=⟨i,h⟩ ↔ j.val=i := ⟨fun hh => congrArg Fin.val hh,fun hv => Fin.ext hv⟩
  rw [hval]
  omega

theorem original_marked_prefix_antitone488 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ) :
    Antitone (fun i : ℕ => actualCoefficient460 inc f x (originalMarkedPrefix488 r i)) := by
  intro i j hij z hz
  simp only [actualCoefficient460,Submodule.mem_inf,Submodule.mem_iInf] at hz ⊢
  exact ⟨hz.1,fun k => hz.2 ⟨k.val,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp k.property).2.trans_le hij⟩⟩⟩

#print axioms original_marked_prefix_card488
#print axioms original_marked_prefix_succ488
#print axioms original_marked_prefix_antitone488
end
end RectangularH3.FortyEight.SmallWide
