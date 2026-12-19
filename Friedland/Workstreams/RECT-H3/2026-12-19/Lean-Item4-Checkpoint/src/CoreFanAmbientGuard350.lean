import CoreFanAmbientQuotient348
import CoreFanIntrinsicRecord321

/-! A guard certified by any physical marked-product quotient pulls
back to a nonempty open of its ambient mark family. The auxiliary
basis choices are frozen at the witness. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
noncomputable section
variable {σ J Q τ : Type} [Fintype J] [Fintype Q]
variable [DecidableEq J] [DecidableEq Q]

theorem fan_quotient_basis_unit350 (B : Matrix (J ⊕ Q) J ℂ)
    (C₀ : Matrix (J ⊕ Q) Q ℂ) (M : Matrix Q (J ⊕ Q) ℂ)
    (hBi : Function.Injective B.mulVec) (hB : M*B=0) (hC : M*C₀=1) :
    IsUnit (fanQuotientBasis348 B C₀).det := by
  classical
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro s t hst
  have hsum (u : J ⊕ Q → ℂ) :
      (fanQuotientBasis348 B C₀) *ᵥ u = B *ᵥ (u ∘ Sum.inl) + C₀ *ᵥ (u ∘ Sum.inr) := by
    funext i
    simp [Matrix.mulVec, dotProduct, fanQuotientBasis348, Fintype.sum_sum_type]
  rw [hsum,hsum] at hst
  have hd := congrArg M.mulVec hst
  simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,hB,hC,Matrix.zero_mulVec,
    Matrix.one_mulVec,zero_add] at hd
  have hl := hBi (by simpa only [hd, add_left_inj] using hst)
  funext i
  rcases i with i | i
  · exact congrFun hl i
  · exact congrFun hd i

theorem fan_ambient_quotient_guard350
    (B : Matrix (J ⊕ Q) J (MvPolynomial σ ℂ))
    (M : Matrix Q (J ⊕ Q) ℂ) (x₀ : σ → ℂ)
    (hBi : Function.Injective (B.map (eval x₀)).mulVec)
    (hB : M*B.map (eval x₀)=0) (hM : Function.Surjective M.mulVec)
    (E : (Q × (J ⊕ Q) → ℂ) →ₗ[ℂ] (τ → ℂ))
    (P : MvPolynomial τ ℂ) (hP : eval (E (fun i => M i.1 i.2)) P ≠ 0) :
    ∃ C₀ : Matrix (J ⊕ Q) Q ℂ,
      Generic (fun x : σ → ℂ =>
        let A := fanQuotientBasis348 (B.map (eval x)) C₀
        A.det ≠ 0 ∧ eval (E (fun i => fanQuotientTail348 A⁻¹ i.1 i.2)) P ≠ 0) := by
  classical
  obtain ⟨C₀,hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hM
  let D := (fanQuotientBasis348 B (C₀.map C)).det
  let N : Q × (J ⊕ Q) → MvPolynomial σ ℂ :=
    fun i => fanQuotientTail348 (fanQuotientBasis348 B (C₀.map C)).adjugate i.1 i.2
  let A (x : σ → ℂ) := fanQuotientBasis348 (B.map (eval x)) C₀
  have hDet (x : σ → ℂ) : eval x D = (A x).det := by
    rw [show D = _ from rfl, RingHom.map_det, RingHom.mapMatrix_apply, fan_quotient_basis_map348]
  obtain ⟨n,hn⟩ := fan_linear_readout_denominator321 E D N
  have hRead (x : σ → ℂ) :
      (fun i => eval x (n i) / eval x D) = E (fun i => fanQuotientTail348 (A x)⁻¹ i.1 i.2) := by
    funext i
    rw [hn]
    apply congrArg (fun z => E z i)
    funext j
    exact fan_quotient_chart_read348 B C₀ x j.1 j.2
  have h₀ : (A x₀).det ≠ 0 :=
    (fan_quotient_basis_unit350 _ C₀ M hBi hB hC).ne_zero
  have hr₀ : fanQuotientTail348 (A x₀)⁻¹ = M :=
    fan_quotient_chart_exact348 _ C₀ M hB hC h₀
  let H := fanRecordGuardNum286 D n P
  have hH : eval x₀ H ≠ 0 := by
    rw [show H = _ from rfl, fan_record_guard_clear286 D n P x₀ (by rwa [hDet]),
      hRead,hr₀,hDet]
    exact mul_ne_zero (pow_ne_zero _ h₀) hP
  have hD₀ : D ≠ 0 := fun h => h₀ (by rw [← hDet,h,map_zero])
  have hH₀ : H ≠ 0 := fun h => hH (by rw [h,map_zero])
  refine ⟨C₀,D*H,mul_ne_zero hD₀ hH₀,?_⟩
  intro x hx
  rw [map_mul] at hx
  have hd := left_ne_zero_of_mul hx
  refine ⟨(hDet x) ▸ hd,?_⟩
  have hNx := right_ne_zero_of_mul hx
  rw [show H = _ from rfl, fan_record_guard_clear286 D n P x hd,hRead] at hNx
  exact right_ne_zero_of_mul hNx

#print axioms fan_ambient_quotient_guard350
end
end RectangularH3.FortyEight.SmallWide
