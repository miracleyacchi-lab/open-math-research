import CoreFanPhysicalRestoredTest388
import CoreFanActualJointSeed325

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
noncomputable section
variable {p s k B : ℕ} {O σ κ : Type} [Fintype O] [DecidableEq O]
  [Fintype σ]

def physicalIntrinsicSplit392 (mark : Fin k ↪ Fin p)
    (F : FanPrivate344 (Fin k) O (Fin B)) (A : Fin k → Matrix (Fin B) O ℂ)
    (E : range (fanPrivateProject344 F A) ≃ₗ[ℂ] (κ → ℂ)) :
    (κ ⊕ (ReserveNonmark192 mark s × O) → ℂ) ≃ₗ[ℂ]
    (((ReserveNonmark192 mark s × O) → ℂ) × range (fanPrivateProject344 F A)) where
  toFun v := (v ∘ Sum.inr, E.symm (v ∘ Sum.inl))
  invFun v := Sum.elim (E v.2) v.1
  left_inv := by intro v; funext i; cases i <;> simp
  right_inv := by intro v; apply Prod.ext <;> simp [Function.comp_def]
  map_add' := by intro x y; exact Prod.ext rfl (map_add _ _ _)
  map_smul' := by
    intro a x
    change (a • (x ∘ Sum.inr), E.symm (a • (x ∘ Sum.inl))) =
      (a • (x ∘ Sum.inr), a • E.symm (x ∘ Sum.inl))
    exact Prod.ext rfl (map_smul E.symm a (x ∘ Sum.inl))

/-- Use the actual rational numerator/denominator Jacobian from the
seed, with output reindexing only. No fresh derivative is sampled. -/
theorem physical_intrinsic_literal_seed392
    (mark : Fin k ↪ Fin p)
    (F : FanPrivate344 (Fin k) O (Fin B)) (A : Fin k → Matrix (Fin B) O ℂ)
    (E : range (fanPrivateProject344 F A) ≃ₗ[ℂ] (κ → ℂ))
    (den : MvPolynomial σ ℂ)
    (num : κ ⊕ (ReserveNonmark192 mark s × O) → MvPolynomial σ ℂ)
    (z : σ → ℂ) (hJ : Function.Surjective (fanRecordJac286 den num z).mulVec) :
    let J := (physicalIntrinsicSplit392 mark F A E).toLinearMap.comp
      (fanRecordJac286 den num z).mulVecLin
    Function.Surjective J ∧
      ∀ v, J v = 0 ↔ (fanRecordJac286 den num z).mulVec v = 0 := by
  refine ⟨(physicalIntrinsicSplit392 mark F A E).surjective.comp hJ,?_⟩
  intro v
  change physicalIntrinsicSplit392 mark F A E ((fanRecordJac286 den num z).mulVec v) = 0 ↔ _
  rw [← map_zero (physicalIntrinsicSplit392 mark F A E), (physicalIntrinsicSplit392 mark F A E).injective.eq_iff]

#print axioms physical_intrinsic_literal_seed392
end
end RectangularH3.FortyEight.SmallWide
