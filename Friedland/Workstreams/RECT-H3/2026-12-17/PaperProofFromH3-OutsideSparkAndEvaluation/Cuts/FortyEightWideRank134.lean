import FortyEightActualForms133
import CorrelatedEvaluationArchive133
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The original parent lists may have unequal width. Restricting a
cut to a chosen common-width sublist loses no more pivots than its
true codimension in the wider list. -/
namespace RectangularH3.FortyEight
open Module Submodule Set
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]

theorem subspace_cut_codim134 {P C D : Submodule K X}
    [Module.Finite K P] (hC : C ≤ P) (hD : D ≤ P) :
    finrank K C - finrank K ↥(C ⊓ D) ≤ finrank K P - finrank K D := by
  have _ : Module.Finite K C := Submodule.finiteDimensional_of_le hC
  have _ : Module.Finite K D := Submodule.finiteDimensional_of_le hD
  have h := Submodule.finrank_sup_add_finrank_inf_eq C D
  have hle := Submodule.finrank_mono (sup_le hC hD)
  omega

theorem productSpace_mono134 {n : ℕ} {C D : Fin n → Submodule K (Dual K X)}
    (h : ∀ i, C i ≤ D i) : productSpace C ≤ productSpace D := by
  unfold productSpace
  apply Submodule.span_mono
  rintro _ ⟨f,rfl⟩
  let g (i : Fin n) : D i := ⟨(f i).val,h i (f i).property⟩
  exact ⟨g,rfl⟩

theorem actual_wide_cut_rank134 [Infinite K] {n q₀ A : ℕ} {q : Fin (n+1) → ℕ}
    (f : ∀ i, Fin (q i) → Dual K X) (hf : ∀ i, LinearIndependent K (f i))
    (s : ∀ i, Fin q₀ ↪ Fin (q i))
    (hJoint : JointPrefix133 A (fun i j => f i (s i j))) (hqa : q₀ ≤ A)
    (D : Fin (n+1) → Submodule K (Dual K X))
    (hD : ∀ i, D i ≤ span K (range (f i))) :
    (lowChoices132 (n+1) q₀ A).card ≤
      finrank K (productSpace D) +
        (lowChoices132 n q₀ A).card * ∑ i, (q i - finrank K (D i)) := by
  let P (i : Fin (n+1)) := span K (range (f i))
  let F (i : Fin (n+1)) (j : Fin q₀) := f i (s i j)
  let C (i : Fin (n+1)) := span K (range (F i))
  let T (i : Fin (n+1)) := C i ⊓ D i
  have hc (i : Fin (n+1)) : C i ≤ P i := Submodule.span_mono
    (by rintro _ ⟨j,rfl⟩; exact ⟨s i j,rfl⟩)
  have _ (i : Fin (n+1)) : Module.Finite K (P i) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have _ (i : Fin (n+1)) : Module.Finite K (D i) :=
    Submodule.finiteDimensional_of_le (hD i)
  have _ : Module.Finite K (productSpace D) := productSpace_finite D
  have hd := actual_form_cut_rank133 hJoint hqa T (fun _ => inf_le_left)
  change _ ≤ finrank K (productSpace T) + _ at hd
  have hp (i : Fin (n+1)) : finrank K (P i) = q i := by
    rw [finrank_span_eq_card (hf i),Fintype.card_fin]
  have hc' (i : Fin (n+1)) : finrank K (C i) = q₀ := by
    change finrank K (span K (range (f i ∘ s i))) = q₀
    rw [finrank_span_eq_card ((hf i).comp (s i) (s i).injective),Fintype.card_fin]
  have hcost (i : Fin (n+1)) : q₀-finrank K (T i) ≤ q i-finrank K (D i) := by
    rw [←hp i,←hc' i]
    exact subspace_cut_codim134 (hc i) (hD i)
  exact hd.trans (Nat.add_le_add
    (Submodule.finrank_mono (productSpace_mono134 (fun _ => inf_le_right)))
    (Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun i _ => hcost i))))

#print axioms actual_wide_cut_rank134
end
end RectangularH3.FortyEight
