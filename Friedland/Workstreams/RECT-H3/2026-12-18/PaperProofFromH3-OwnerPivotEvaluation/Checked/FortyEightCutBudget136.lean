import FortyEightColumnCost136
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace RectangularH3.FortyEight
open Module Matrix Set
noncomputable section
variable {a b r H : ℕ}

theorem graded_cut_owner136 (S : Submodule ℂ (Fin b → Fin a → ℂ))
    (m : Fin b → ℕ) (v : ∀ j, Fin (m j) → Fin a → ℂ)
    (hrad : ∀ j i, (Pi.single j (v j i) : Fin b → Fin a → ℂ) ∈ S) :
    ∀ j, gradedCut136 S j ≤ (Submodule.span ℂ (range (v j))).dualAnnihilator := by
  intro j f hf
  apply (Submodule.mem_dualAnnihilator f).mpr
  intro x hx
  apply LinearMap.mem_ker.mp
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ (range (v j)) ≤ LinearMap.ker f) hx
  rintro _ ⟨i,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply (Submodule.mem_dualAnnihilator f).mp hf
  refine Submodule.mem_map.mpr ⟨Pi.single j (v j i),graded_single S j _ (hrad j i),?_⟩
  simp

theorem owner_ann_finrank136 {m : ℕ} (v : Fin m → Fin a → ℂ)
    (hli : LinearIndependent ℂ v) :
    finrank ℂ (Submodule.span ℂ (range v)).dualAnnihilator = a-m := by
  have ht := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span ℂ (range v))
  rw [finrank_span_eq_card hli,Fintype.card_fin,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at ht
  omega

theorem graded_cut_budget136 (S : Submodule ℂ (Fin b → Fin a → ℂ))
    (m : Fin b → ℕ) (v : ∀ j, Fin (m j) → Fin a → ℂ)
    (hrad : ∀ j i, (Pi.single j (v j i) : Fin b → Fin a → ℂ) ∈ S)
    (hli : ∀ j, LinearIndependent ℂ (v j))
    (hm : ∑ j, m j = r) (hS : finrank ℂ S = r+H) :
    ∑ j, (a - m j - finrank ℂ (gradedCut136 S j)) = H := by
  have hmle (j : Fin b) : m j ≤ a := by
    have hl := (hli j).fintype_card_le_finrank
    simpa using hl
  have hd (j : Fin b) : finrank ℂ (column (graded S) j) + finrank ℂ (gradedCut136 S j) = a := by
    rw [gradedCut136,Subspace.finrank_add_finrank_dualAnnihilator_eq,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hl (j : Fin b) : finrank ℂ (gradedCut136 S j) ≤ a - m j := by
    rw [← owner_ann_finrank136 (v j) (hli j)]
    exact Submodule.finrank_mono (graded_cut_owner136 S m v hrad j)
  have he (j : Fin b) : (a - m j - finrank ℂ (gradedCut136 S j)) + m j =
      finrank ℂ (column (graded S) j) := by
    have h₁ := hd j
    have h₂ := hl j
    have h₃ := hmle j
    omega
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => he j)
  rw [Finset.sum_add_distrib,hm,split_dimension _ (graded_split _),graded_dimension,hS] at hh
  omega

#print axioms graded_cut_budget136
end
end RectangularH3.FortyEight
