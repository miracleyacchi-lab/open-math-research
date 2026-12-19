import CoreFanHigherLiteralAmbient416

/-! Exact coordinate readback on the fixed ambient inverse-tail: the
scalar cells and the marked core column matrices are the original
ones, not independently selected representatives. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap
open scoped BigOperators
noncomputable section
variable {U V Z J Q : Type} [Fintype U] [Fintype V] [Fintype Z] [Fintype J] [Fintype Q]
  [DecidableEq U] [DecidableEq V] [DecidableEq Z] [DecidableEq J] [DecidableEq Q]

omit [Fintype V] [Fintype Z] [Fintype Q] [DecidableEq Q] in
theorem higherFullCore_scalar430
    (L : (U × V → ℂ) →ₗ[ℂ] (Q→ℂ)) (F : U → (Z→ℂ) →ₗ[ℂ] (Q→ℂ))
    (i : U) (j : V) :
    fullCoreMap196 L F (Pi.single (i,Sum.inl j) 1) = L (Pi.single (i,j) 1) := by
  classical
  have hv : (Pi.single (i,Sum.inl j) 1 : U × (V ⊕ Z)→ℂ) =
      scalarCoreProduct196 (Pi.single i 1) (Pi.single j 1) 0 := by
    funext ⟨u,z⟩
    rcases z with z|z <;> by_cases hi : u=i <;> simp [scalarCoreProduct196,productVector196,Pi.single_apply,hi,Prod.mk.injEq]
  have hs : productVector196 (Pi.single i (1:ℂ)) (Pi.single j (1:ℂ)) = Pi.single (i,j) 1 := by
    funext ⟨u,v⟩
    by_cases hi : u=i <;> simp [productVector196,Pi.single_apply,hi,Prod.mk.injEq]
  rw [hv,fullCoreMap_apply196,hs]
  simp

omit [Fintype V] [Fintype Z] [Fintype Q] [DecidableEq Q] in
theorem higherFullCore_private430
    (L : (U × V → ℂ) →ₗ[ℂ] (Q→ℂ)) (F : U → (Z→ℂ) →ₗ[ℂ] (Q→ℂ))
    (i : U) (j : Z) :
    fullCoreMap196 L F (Pi.single (i,Sum.inr j) 1) = F i (Pi.single j 1) := by
  classical
  have hv : (Pi.single (i,Sum.inr j) 1 : U × (V ⊕ Z)→ℂ) =
      scalarCoreProduct196 (Pi.single i 1) 0 (Pi.single j 1) := by
    funext ⟨u,z⟩
    rcases z with z|z <;> by_cases hi : u=i <;> simp [scalarCoreProduct196,productVector196,Pi.single_apply,hi,Prod.mk.injEq]
  rw [hv,fullCoreMap_apply196]
  have hs : productVector196 (Pi.single i (1:ℂ)) (0 : V→ℂ)=0 := by
    funext ⟨u,v⟩
    simp [productVector196]
  rw [hs,map_zero,zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem higherFixedCells430
    (L : (U × V → ℂ) →ₗ[ℂ] (Q→ℂ)) (F : U → (Z→ℂ) →ₗ[ℂ] (Q→ℂ))
    (e : J ⊕ Q ≃ U × (V ⊕ Z))
    (T : Matrix (J ⊕ Q) (J ⊕ Q) ℂ)
    (hT : fanQuotientTail348 T⁻¹ =
      (LinearMap.toMatrix' (fullCoreMap196 L F)).submatrix (Equiv.refl Q) e) :
    (∀ i j q, fanQuotientTail348 T⁻¹ q (e.symm (i,Sum.inl j)) = L (Pi.single (i,j) 1) q) ∧
    (∀ i j q, fanQuotientTail348 T⁻¹ q (e.symm (i,Sum.inr j)) = F i (Pi.single j 1) q) := by
  constructor
  · intro i j q
    rw [hT]
    change LinearMap.toMatrix' (fullCoreMap196 L F) q (e (e.symm (i,Sum.inl j))) = _
    rw [e.apply_symm_apply,LinearMap.toMatrix'_apply,higherFullCore_scalar430]
  · intro i j q
    rw [hT]
    change LinearMap.toMatrix' (fullCoreMap196 L F) q (e (e.symm (i,Sum.inr j))) = _
    rw [e.apply_symm_apply,LinearMap.toMatrix'_apply,higherFullCore_private430]

#print axioms higherFixedCells430
end
end RectangularH3.FortyEight.SmallWide
