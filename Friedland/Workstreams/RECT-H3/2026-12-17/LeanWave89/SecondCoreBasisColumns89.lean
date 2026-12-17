import SecondCoreBasis89

namespace RectangularH3.SecondCore87
open scoped BigOperators
variable {K Y D J V : Type*} [Field K] [Fintype J]
  [AddCommGroup Y] [Module K Y] [AddCommGroup D] [Module K D]
  {E : J → Type*}
  (A : Y →ₗ[K] Y) (P : Y →ₗ[K] D) (C : J → Y →ₗ[K] Y)
  (agree : ∀ v : Y, P v = 0 → A v = v)
  (p : Module.Basis V K (LinearMap.ker P)) (b : ∀ j, Module.Basis (E j) K Y)

theorem core_basis_left89 (i : V) :
    ((coreBasis89 A P C agree p b (.inl i)).val : Y × Y × (J → Y)) =
      (-(p i : Y),(p i : Y),0) := by
  classical
  rw [coreBasis89, Module.Basis.map_apply]
  change coreLift89 A P C ((p.prod (Pi.basis b)) (.inl i)) = _
  simp [coreLift89]

theorem core_basis_right89 [DecidableEq J] (j : J) (i : E j) (lam : K)
    (heig : C j (b j i) - A (b j i) = lam • b j i) :
    ((coreBasis89 A P C agree p b (.inr ⟨j,i⟩)).val : Y × Y × (J → Y)) =
      (-(lam • b j i),-b j i,Pi.single j (b j i)) := by
  classical
  rw [coreBasis89, Module.Basis.map_apply]
  change coreLift89 A P C ((p.prod (Pi.basis b)) (.inr ⟨j,i⟩)) = _
  change (_,_,_) = (_,_,_)
  simp only [Module.Basis.prod_apply_inr_fst,Module.Basis.prod_apply_inr_snd,
    Pi.basis_apply, Submodule.coe_zero,neg_zero,zero_sub]
  let X : J → Y := Pi.single j (b j i)
  change (-(∑ k, (C k (X k) - A (X k))), -(∑ k, X k), X) = _
  have hsum : (∑ k, (C k (X k) - A (X k))) = C j (b j i) - A (b j i) := by
      rw [Finset.sum_eq_single j]
      · simp [X]
      · intro k _ h
        simp [X,h]
      · simp
  have hv : (∑ k, X k) = b j i := by simp [X]
  rw [hsum,hv,heig]

#print axioms core_basis_left89
#print axioms core_basis_right89
end RectangularH3.SecondCore87
