import CoreFanWeightedShortLift395
import Mathlib.LinearAlgebra.TensorProduct.Basis

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
open scoped TensorProduct BigOperators
noncomputable section

def actualPairTensor423 (a b : ℕ) :
    ((Fin a → ℂ) ⊗[ℂ] (Fin b → ℂ)) ≃ₗ[ℂ] (Fin a × Fin b → ℂ) :=
  ((Pi.basisFun ℂ (Fin a)).tensorProduct (Pi.basisFun ℂ (Fin b))).equivFun

theorem actual_pair_tensor_tmul423 {a b : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ)
    (p : Fin a × Fin b) :
    actualPairTensor423 a b (x ⊗ₜ[ℂ] y) p=x p.1*y p.2 := by
  rcases p with ⟨i,j⟩
  simp [actualPairTensor423,Basis.equivFun_apply,smul_eq_mul,mul_comm]

variable {a b c r : ℕ} {I J T : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype T] [DecidableEq T]

/-- Translate the no-outside theorem into the exact scalar tensor
relation consumed by the selected contact rank proof. Both radials
and tangent columns are lifted through the same coordinate equivalence. -/
theorem actual_short_tensor_relation423
    (e : I ⊕ J ≃ Fiber293 a b c) (t : T ↪ Fin r)
    (hD : fanRawPolyDen307 (r:=r) e≠0) (hab : a≤b)
    (outside : Fin a ↪ {i : Fin r // i ∉ Set.range t}) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let m := literalMarkOf294 (x ∘ Sum.inl)
      let R := (rawRadialSpan313 (x ∘ Sum.inl)).comap (actualPairTensor423 a b).toLinearMap
      ∀ G : Module.Dual ℂ (Fin a × Fin b → ℂ), G≠0 →
        G∈(extendedContact308 Sum.inl (fanRawWord307 e) x).dualAnnihilator →
        (∀ i, G∈(range ((extendedPair308 (c:=c) Sum.inl (t i)).map (eval x)).mulVecLin).dualAnnihilator) →
        ∀ W : T → Col302 a b c → ℂ,
          (∀ i, ((extendedBorder308 Sum.inl (fanRawWord307 e) (t i)).map (eval x))*ᵥ W i=0) →
          let E := ∑ i, ((fun j => W i (.inl (.inl j))) ⊗ₜ[ℂ] m.y (t i) +
            m.x (t i) ⊗ₜ[ℂ] (fun j => W i (.inl (.inr j))))
          E∈R → ∃ u : T → ℂ, E=∑ i, u i • (m.x (t i) ⊗ₜ[ℂ] m.y (t i))) := by
  classical
  apply (fan_weighted_short_relation_lift395 e t hD hab outside).mono
  intro x hx
  dsimp only
  intro G hG hZ hZi W hW hR
  let m := literalMarkOf294 (x ∘ Sum.inl)
  let E := ∑ i, ((fun j => W i (.inl (.inl j))) ⊗ₜ[ℂ] m.y (t i) +
    m.x (t i) ⊗ₜ[ℂ] (fun j => W i (.inl (.inr j))))
  let S := ∑ i, ((contactImagePoly300 (c:=c) (t i)).map (eval (x ∘ Sum.inl)))*ᵥ W i
  have hES : actualPairTensor423 a b E=S := by
    funext p
    simp only [E,S,map_sum,map_add,Finset.sum_apply,Pi.add_apply,actual_pair_tensor_tmul423,
      contact_image_eval300,m]
  have hS : S∈rawRadialSpan313 (x ∘ Sum.inl) := hES ▸ hR
  obtain ⟨u,hu⟩ := hx G hG hZ hZi W hW hS
  refine ⟨u,(actualPairTensor423 a b).injective ?_⟩
  change actualPairTensor423 a b E=_
  have hu' : S=∑ i, u i • literalRadial302 (x ∘ Sum.inl) (t i) := hu
  rw [hES,hu',map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  funext p
  simp only [map_smul,Pi.smul_apply,actual_pair_tensor_tmul423,literalRadial302]

#print axioms actual_short_tensor_relation423
end
end RectangularH3.FortyEight.SmallWide
