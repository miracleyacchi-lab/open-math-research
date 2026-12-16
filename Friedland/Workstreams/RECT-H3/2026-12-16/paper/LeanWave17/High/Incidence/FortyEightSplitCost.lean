import FortyEightSplit
import FortyEightActualExit

/-! Exact moving-quotient loss H after column splitting: the dimension
of its preimage minus the number r of independent radial labels. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {K : Type*} [Field K] {a b r H E : ℕ}

def splitCut (S : Submodule K (Fin b → Fin a → K)) (j : Fin b) :=
  (column S j).dualAnnihilator

theorem splitCut_vanishes (S : Submodule K (Fin b → Fin a → K))
    (P : Fin b → Submodule K (Dual K (Fin a → K))) (j : Fin b)
    (f : Dual K (Fin a → K)) (hf : f ∈ (P j ⊓ splitCut S j : Submodule K _))
    (w : Fin b → Fin a → K) (hw : w ∈ S) : f (w j) = 0 :=
  (Submodule.mem_dualAnnihilator f).mp hf.2 _ (Submodule.mem_map.mpr ⟨w,hw,rfl⟩)

theorem splitCut_cost (S : Submodule K (Fin b → Fin a → K))
    (P : Fin b → Submodule K (Dual K (Fin a → K)))
    (hs : Split S) (hr : finrank K S = r+H)
    (ht : ∀ j, splitCut S j ≤ P j)
    (hp : ∑ j, finrank K (P j) = E) (he : E+r = a*b) :
    ∑ j, cutSize P (splitCut S) j = (H : ℝ) := by
  have hdim (j : Fin b) : finrank K (column S j) + finrank K (splitCut S j) = a := by
    rw [splitCut,Subspace.finrank_add_finrank_dualAnnihilator_eq,
      finrank_pi,Fintype.card_fin]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hdim j)
  rw [Finset.sum_add_distrib, split_dimension S hs, hr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.mul_comm b a] at hsum
  have heq (j : Fin b) :
      (finrank K (P j) - finrank K (P j ⊓ splitCut S j : Submodule K _)) +
        finrank K (splitCut S j) = finrank K (P j) := by
    rw [inf_eq_right.mpr (ht j)]
    exact Nat.sub_add_cancel (Submodule.finrank_mono (ht j))
  have hl := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => heq j)
  rw [Finset.sum_add_distrib, hp] at hl
  unfold cutSize
  rw [← Nat.cast_sum]
  exact congrArg (fun k : ℕ => (k : ℝ)) (by omega)

theorem owner_cuts (S : Submodule K (Fin b → Fin a → K))
    (p : Fin b → ℕ) (X : ∀ j, Matrix (Fin (p j)) (Fin a) K)
    (hrad : ∀ j i, (Pi.single j ((X j).row i) : Fin b → Fin a → K) ∈ S)
    (j : Fin b) : splitCut S j ≤ ownerPlane (X j) := by
  apply Submodule.dualAnnihilator_anti
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.mem_map.mpr ⟨_,hrad j i,Pi.single_eq_same _ _⟩

#print axioms splitCut_vanishes
#print axioms splitCut_cost
#print axioms owner_cuts
end
end RectangularH3.FortyEight
