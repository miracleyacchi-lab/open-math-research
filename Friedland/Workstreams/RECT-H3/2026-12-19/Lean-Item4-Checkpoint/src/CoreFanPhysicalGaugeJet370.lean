import CoreFanPhysicalRadialRecord366
import CoreFanFoldedLow280
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic

/-! Quotient-basis derivatives along a single genuine rank-preserving
quotient arc. These are selected-cross directions, not all directions
of a frozen-complement representative. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module Matrix Filter
open scoped Topology BigOperators
noncomputable section

variable {Q D : Type*} [Fintype Q] [DecidableEq Q]
  [AddCommGroup D] [Module ℂ D]

def physicalGaugeRecord370 (F : D →ₗ[ℂ] (Q → ℂ)) (A : Matrix Q Q ℂ) (t : ℂ) :
    D →ₗ[ℂ] (Q → ℂ) :=
  ((1 + t • A).mulVecLin).comp F

theorem physical_gauge_record_same_ker370
    (F : D →ₗ[ℂ] (Q → ℂ)) (A : Matrix Q Q ℂ) :
    ∀ᶠ t : ℂ in 𝓝 0, ker (physicalGaugeRecord370 F A t) = ker F := by
  have hc (i j : Q) : Continuous (fun t : ℂ => (1 + t • A : Matrix Q Q ℂ) i j) := by
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hDet : Continuous (fun t : ℂ => (1 + t • A : Matrix Q Q ℂ).det) := by
    simp_rw [Matrix.det_apply]
    refine continuous_finsetSum _ fun l _ => Continuous.const_smul ?_ _
    exact continuous_finsetProd _ fun j _ => hc (l j) j
  have ho : ∀ᶠ t : ℂ in 𝓝 0, (1 + t • A : Matrix Q Q ℂ).det ≠ 0 :=
    hDet.continuousAt.eventually_ne (by simp)
  filter_upwards [ho] with t ht
  have hinj : Function.Injective (1 + t • A : Matrix Q Q ℂ).mulVec :=
    Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht))
  ext d
  change (1 + t • A : Matrix Q Q ℂ) *ᵥ F d = 0 ↔ F d = 0
  constructor
  · intro h
    apply hinj
    simpa using h
  · intro h
    simp [h]

theorem physical_gauge_record_jet370
    (F : D →ₗ[ℂ] (Q → ℂ)) (A : Matrix Q Q ℂ) (d : D) (q : Q) :
    HasDerivAt (fun t : ℂ => physicalGaugeRecord370 F A t d q)
      ((A.mulVecLin.comp F) d q) 0 := by
  change HasDerivAt (fun t : ℂ => ((1 + t • A : Matrix Q Q ℂ) *ᵥ F d) q)
    ((A *ᵥ F d) q) 0
  simpa only [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,one_mul] using
    (((hasDerivAt_id' (0:ℂ)).mul_const ((A *ᵥ F d) q)).const_add (F d q))

/-- The selected contact tests see all first-order values in their actual
common quotient when the selected vectors are independent there.
The witness is one endomorphism of that quotient, not one separately
perturbed quotient per label. -/
theorem physical_selected_record_gauge_rank370 {k m p : ℕ}
    (F : D →ₗ[ℂ] (Q → ℂ)) (v : Fin k × Fin m → D)
    (hv : LinearIndependent ℂ (fun i => F (v i)))
    (test : Fin k → (Q → ℂ) →ₗ[ℂ] (Fin p → ℂ))
    (htest : ∀ i, Function.Surjective (test i)) :
    ∀ requested : Fin k × Fin m → Fin p → ℂ,
      ∃ A : Matrix Q Q ℂ,
        (∀ i, test i.1 ((A.mulVecLin.comp F) (v i)) = requested i) ∧
        (∀ d q, HasDerivAt (fun t : ℂ => physicalGaugeRecord370 F A t d q)
          ((A.mulVecLin.comp F) d q) 0) ∧
        (∀ᶠ t : ℂ in 𝓝 0, ker (physicalGaugeRecord370 F A t) = ker F) := by
  intro requested
  obtain ⟨A,hA⟩ := core_small_eval_onto278 (fun i => F (v i)) hv test htest requested
  refine ⟨A.toMatrix',?_,physical_gauge_record_jet370 F _,
    physical_gauge_record_same_ker370 F _⟩
  intro i
  change test i.1 (A.toMatrix' *ᵥ F (v i)) = requested i
  rw [LinearMap.toMatrix'_mulVec]
  exact congrFun hA i

/-- The linear map of selected quotient-record derivatives. -/
def physicalGaugeDerivative370 {k m p : ℕ} (F : D →ₗ[ℂ] (Q → ℂ))
    (v : Fin k × Fin m → D) (test : Fin k → (Q → ℂ) →ₗ[ℂ] (Fin p → ℂ)) :
    Matrix Q Q ℂ →ₗ[ℂ] (Fin k × Fin m → Fin p → ℂ) where
  toFun A i := test i.1 (A *ᵥ F (v i))
  map_add' := by intros; funext i j; simp [Matrix.add_mulVec]
  map_smul' := by intros; funext i j; simp [Matrix.smul_mulVec]

theorem physical_selected_gauge_finrank370
    {I U V : Type*} [Fintype I] [DecidableEq U] [DecidableEq V] {k m p : ℕ}
    (first : I ↪ U) (second : I ↪ V) (R : Submodule ℂ (U → V → ℂ))
    (v : Fin k × Fin m → U → V → ℂ) (hv : LinearIndependent ℂ v)
    (hRecord : ∀ j, v j ∈ physicalCellRecord323 first second)
    (hNoOutside : ∀ z ∈ Submodule.span ℂ (Set.range v), z ∈ R →
      ∃ s : I → ℂ, z = ∑ i, s i • physicalSelectedRadial366 first second i)
    (E : ((U → V → ℂ) ⧸ R) ≃ₗ[ℂ] (Q → ℂ))
    (test : Fin k → (Q → ℂ) →ₗ[ℂ] (Fin p → ℂ))
    (htest : ∀ i, Function.Surjective (test i)) :
    finrank ℂ (LinearMap.range (physicalGaugeDerivative370
      (E.toLinearMap.comp R.mkQ) v test)) = k*m*p := by
  let F := E.toLinearMap.comp R.mkQ
  have hV := fan_physical_record_quotient_independent366 first second R v hv hRecord hNoOutside
  have hF : LinearIndependent ℂ (fun i => F (v i)) :=
    hV.map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  have hs : Function.Surjective (physicalGaugeDerivative370 F v test) := by
    intro y
    obtain ⟨A,hA,_,_⟩ := physical_selected_record_gauge_rank370 F v hF test htest y
    exact ⟨A,funext hA⟩
  rw [LinearMap.range_eq_top.mpr hs,finrank_top]
  repeat rw [Module.finrank_pi_fintype]
  simp

#print axioms physical_selected_record_gauge_rank370
#print axioms physical_selected_gauge_finrank370
end
end RectangularH3.FortyEight.SmallWide
