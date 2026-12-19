import CoreFanHigherEndpointGuard358
import CoreFanHigherChartMatrix359

/-! The actual last-row map of the HIGHER path is an affine polynomial
matrix in the exact endpoint selector. No inverse or choice is part of the
endpoint parameter list. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
open scoped BigOperators
noncomputable section

def higherEndpointPoly360 {m d D : ℕ}
    (E : Fin m → HigherV216 ℂ d ≃ₗ[ℂ] HigherV216 ℂ d)
    (P : HigherV216 ℂ d →ₗ[ℂ] (Fin D → ℂ)) :
    Matrix ((Fin m × Fin (d+1)) ⊕ Fin D) (Fin (d+1))
      (MvPolynomial (HigherEndpointIndex210 (Fin m) d) ℂ) :=
  fun t b => Sum.elim (fun ia =>
    ∑ j, C (LinearMap.toMatrix' (E ia.1).toLinearMap ia.2 j) * X (ia.1,j,b))
    (fun a => C (LinearMap.toMatrix' P a b)) t

theorem higherEndpointPoly_eval360 {m d D : ℕ}
    (E : Fin m → HigherV216 ℂ d ≃ₗ[ℂ] HigherV216 ℂ d)
    (P : HigherV216 ℂ d →ₗ[ℂ] (Fin D → ℂ))
    (pt : HigherEndpointIndex210 (Fin m) d → ℂ) (v : HigherV216 ℂ d) :
    ((higherEndpointPoly360 E P).map (eval pt)).mulVecLin v =
      Sum.elim (fun ia => E ia.1 ((Matrix.of (fun a b => pt (ia.1,a,b))).toLin' v) ia.2) (P v) := by
  let A (i : Fin m) : Matrix (Fin (d+1)) (Fin (d+1)) ℂ :=
    Matrix.of (fun a b => pt (i,a,b))
  funext t
  rcases t with ⟨i,a⟩ | a
  · have h (b : Fin (d+1)) : ((higherEndpointPoly360 E P).map (eval pt)) (.inl (i,a)) b =
        (LinearMap.toMatrix' (E i).toLinearMap * A i) a b := by
      simp [higherEndpointPoly360,Matrix.mul_apply,A]
    change (∑ b, ((higherEndpointPoly360 E P).map (eval pt)) (.inl (i,a)) b * v b) =
      E i ((A i).toLin' v) a
    simp only [h]
    change ((LinearMap.toMatrix' (E i).toLinearMap * A i).mulVec v) a =
      E i ((A i).toLin' v) a
    rw [←Matrix.mulVec_mulVec]
    change ((LinearMap.toMatrix' (E i).toLinearMap).toLin' ((A i).toLin' v)) a = _
    simp only [Matrix.toLin'_toMatrix',LinearEquiv.coe_coe]
  · have h (b : Fin (d+1)) : ((higherEndpointPoly360 E P).map (eval pt)) (.inr a) b =
        LinearMap.toMatrix' P a b := by simp [higherEndpointPoly360]
    change (∑ b, ((higherEndpointPoly360 E P).map (eval pt)) (.inr a) b * v b) = P v a
    simp only [h]
    change ((LinearMap.toMatrix' P).toLin' v) a = P v a
    rw [Matrix.toLin'_toMatrix']

#print axioms higherEndpointPoly_eval360
end
end RectangularH3.FortyEight.SmallWide
