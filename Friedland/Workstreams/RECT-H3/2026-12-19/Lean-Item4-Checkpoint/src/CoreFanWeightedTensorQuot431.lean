import CoreFanActualShortTensor423

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
open scoped TensorProduct
noncomputable section

def fanWeightedTensorQuot431 {a b : ℕ} (R : Submodule ℂ (Fin a × Fin b → ℂ)) :
    ((((Fin a → ℂ) ⊗[ℂ] (Fin b → ℂ)) ⧸ R.comap (actualPairTensor423 a b).toLinearMap)) →ₗ[ℂ]
      ((Fin a × Fin b → ℂ) ⧸ R) :=
  (R.comap (actualPairTensor423 a b).toLinearMap).liftQ
    (R.mkQ.comp (actualPairTensor423 a b).toLinearMap)
    (by
      intro x hx
      apply mem_ker.mpr
      change R.mkQ (actualPairTensor423 a b x)=0
      exact (Submodule.Quotient.mk_eq_zero R).mpr hx)

theorem fan_weighted_tensor_quot_injective431 {a b : ℕ}
    (R : Submodule ℂ (Fin a × Fin b → ℂ)) : Function.Injective (fanWeightedTensorQuot431 R) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨u,rfl⟩ := (R.comap (actualPairTensor423 a b).toLinearMap).mkQ_surjective x
  change R.mkQ (actualPairTensor423 a b u)=0 at hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (show actualPairTensor423 a b u∈R from (Submodule.Quotient.mk_eq_zero R).mp hx)

theorem fan_weighted_tensor_quot_finrank431 {a b : ℕ}
    (R : Submodule ℂ (Fin a × Fin b → ℂ)) (D : Submodule ℂ ((Fin a × Fin b → ℂ) ⧸ R)) :
    finrank ℂ (D.comap (fanWeightedTensorQuot431 R)) ≤ finrank ℂ D := by
  let f := ((fanWeightedTensorQuot431 R).domRestrict (D.comap (fanWeightedTensorQuot431 R))).codRestrict
    D (fun w => w.property)
  exact LinearMap.finrank_le_finrank_of_injective (f:=f)
    (fun x y h => Subtype.ext (fan_weighted_tensor_quot_injective431 R (congrArg Subtype.val h)))

#print axioms fan_weighted_tensor_quot_finrank431
end
end RectangularH3.FortyEight.SmallWide
