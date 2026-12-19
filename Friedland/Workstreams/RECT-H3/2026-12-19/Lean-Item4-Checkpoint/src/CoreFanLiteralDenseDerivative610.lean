import CoreFanPhysicalDominantSeed491
import CoreFanRecordAligned304
import CoreFanPhysicalSeedGerm413

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Matrix RectangularH3.Contact
noncomputable section

/-- A dense literal rational record is a submersion at a point of any
prescribed principal open of its actual source. -/
theorem literal_dense_derivative610 {σ τ : Type*} [Fintype σ] [Fintype τ]
    (D : MvPolynomial σ ℂ) (N : τ → MvPolynomial σ ℂ)
    (literal : (σ → ℂ) → τ → ℂ)
    (hLiteral : ∀ z, eval z D≠0 → (fun i => eval z (N i)/eval z D)=literal z)
    (hHit : ∀ G : MvPolynomial τ ℂ, G≠0 →
      ∃ z : σ → ℂ, eval z D≠0 ∧ eval (fun i => eval z (N i)/eval z D) G≠0) :
    Generic (fun z => ∃ dj : (σ → ℂ) →L[ℂ] (τ → ℂ),
      eval z D≠0 ∧ HasStrictFDerivAt literal dj z ∧ Function.Surjective dj) := by
  obtain ⟨x,hx,hj⟩ := physical_dominant_seed491 D N hHit
  have hn : D≠0 := fun h => hx (by rw [h,map_zero])
  have hDen : Generic (fun x => eval x D≠0) := ⟨D,hn,fun _ h => h⟩
  have hSeed : Function.Surjective ((fanRecordJacNum286 D N).map (eval x)).mulVec := by
    intro y
    let d := eval x D ^ 2
    obtain ⟨v,hv⟩ := hj (d⁻¹ • y)
    refine ⟨v,?_⟩
    rw [fanRecordJac_eval286 D N x hx,Matrix.smul_mulVec,hv]
    change d • (d⁻¹ • y)=y
    rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 hx),one_smul]
  apply (hDen.and (generic_surjective (fanRecordJacNum286 D N) ⟨x,hSeed⟩)).mono
  intro z ⟨hz,hr⟩
  obtain ⟨dj,hDj,hEq,_⟩ := fan_rational_record_strictJac303 D N z hz
  have hLit := physical_readback_principal_germ413 D 1 N literal
    (fun y hy _ => (hLiteral y hy).symm) z hz (by simp)
  exact ⟨dj,hz,hDj.congr_of_eventuallyEq hLit,fun y => by
    let d := eval z D ^ 2
    obtain ⟨v,hv⟩ := hr (d • y)
    rw [fanRecordJac_eval286 D N z hz,Matrix.smul_mulVec] at hv
    have h := congrArg (fun u : τ → ℂ => d⁻¹ • u) hv
    have hnz : d≠0 := pow_ne_zero 2 hz
    have hh : (fanRecordJac286 D N z).mulVec v=y := by
      simpa only [show eval z D ^ 2=d from rfl,smul_smul,
        inv_mul_cancel₀ hnz,one_smul] using h
    exact ⟨v,(hEq v).trans hh⟩⟩

#print axioms literal_dense_derivative610
end
end RectangularH3.FortyEight.SmallWide
