import CoreFanHigherSpanning353
import CoreFanHigherEndpointPoly360

/-! Transport the computed endpoint into the actual common quotient, and
read its physical row chart without depending on its source basis. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
noncomputable section

theorem higherChartBasis364 {Q V : Type} [Fintype Q] [Fintype V] [DecidableEq V]
    (R : Matrix Q Q ℂ) (P : Matrix V Q ℂ) (M : (V→ℂ) →ₗ[ℂ] (Q→ℂ))
    (e : (V→ℂ) ≃ₗ[ℂ] (V→ℂ)) :
    (higherChartRead359 R P (LinearMap.toMatrix' (M.comp e.toLinearMap)) =
      higherChartRead359 R P (LinearMap.toMatrix' M)) ∧
    ((P * LinearMap.toMatrix' (M.comp e.toLinearMap)).det≠0 ↔
      (P*LinearMap.toMatrix' M).det≠0) := by
  let A := LinearMap.toMatrix' e.toLinearMap
  have hA : IsUnit A.det := by
    apply Matrix.isUnit_det_of_right_inverse (B:=LinearMap.toMatrix' e.symm.toLinearMap)
    change LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1
    rw [←LinearMap.toMatrix'_comp]
    have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      exact e.apply_symm_apply
    rw [h,LinearMap.toMatrix'_id]
  rw [LinearMap.toMatrix'_comp]
  refine ⟨higherChartRight359 R P _ A hA,?_⟩
  change (P * (LinearMap.toMatrix' M * A)).det≠0 ↔ _
  rw [←Matrix.mul_assoc,Matrix.det_mul,mul_ne_zero_iff]
  exact ⟨fun h => h.1,fun h => ⟨h,hA.ne_zero⟩⟩

abbrev HigherGraphOut364 (m d D : ℕ) := (Fin m × Fin (d+1)) ⊕ Fin D

def higherPhysicalQuotient364 {m d D : ℕ} {Q : Type}
    (iso : (HigherGraphOut364 m d D → ℂ) ≃ₗ[ℂ] (Q→ℂ)) :
    ((Fin m → HigherV216 ℂ d) × (Fin D→ℂ)) ≃ₗ[ℂ] (Q→ℂ) :=
  higherOutRead353.trans iso

def higherEndpointPhysicalPoly364 {m d D : ℕ} {Q : Type} [Fintype Q]
    (iso : (HigherGraphOut364 m d D → ℂ) ≃ₗ[ℂ] (Q→ℂ))
    (E : Fin m → HigherV216 ℂ d ≃ₗ[ℂ] HigherV216 ℂ d)
    (P : HigherV216 ℂ d →ₗ[ℂ] (Fin D→ℂ)) :
    Matrix Q (Fin (d+1)) (MvPolynomial (HigherEndpointIndex210 (Fin m) d) ℂ) :=
  (LinearMap.toMatrix' iso.toLinearMap).map C * higherEndpointPoly360 E P

theorem higherEndpointPhysicalPoly_eval364 {m d D : ℕ} {Q : Type} [Fintype Q]
    (iso : (HigherGraphOut364 m d D → ℂ) ≃ₗ[ℂ] (Q→ℂ))
    (E : Fin m → HigherV216 ℂ d ≃ₗ[ℂ] HigherV216 ℂ d)
    (P : HigherV216 ℂ d →ₗ[ℂ] (Fin D→ℂ))
    (pt : HigherEndpointIndex210 (Fin m) d → ℂ) (v : HigherV216 ℂ d) :
    ((higherEndpointPhysicalPoly364 iso E P).map (eval pt)).mulVecLin v =
      higherPhysicalQuotient364 iso
        ((fun i => E i ((Matrix.of (fun a b => pt (i,a,b))).toLin' v)),P v) := by
  unfold higherEndpointPhysicalPoly364
  rw [Matrix.map_mul]
  have hc : ((LinearMap.toMatrix' iso.toLinearMap).map C).map (eval pt) =
      LinearMap.toMatrix' iso.toLinearMap := by ext i j; simp
  rw [hc]
  change ((LinearMap.toMatrix' iso.toLinearMap * (higherEndpointPoly360 E P).map (eval pt)).mulVec v) = _
  rw [←Matrix.mulVec_mulVec]
  change (LinearMap.toMatrix' iso.toLinearMap).toLin'
    (((higherEndpointPoly360 E P).map (eval pt)).mulVecLin v) = _
  rw [Matrix.toLin'_toMatrix',higherEndpointPoly_eval360]
  rfl

#print axioms higherChartBasis364
#print axioms higherEndpointPhysicalPoly_eval364
end
end RectangularH3.FortyEight.SmallWide
