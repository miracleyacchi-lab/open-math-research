import CoreFanAmbientGuard350

/-! Transport a *coupled* guard on literal mark coordinates and their
normalized quotient at a physical witness. The ambient mark variables
are retained when clearing the denominator, so mixed terms in the
guard are not replaced by separate nonempty opens. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
noncomputable section
variable {σ J Q τ : Type} [Fintype J] [Fintype Q]
variable [DecidableEq J] [DecidableEq Q]

theorem fan_ambient_joint_guard374
    (B : Matrix (J ⊕ Q) J (MvPolynomial σ ℂ))
    (M : Matrix Q (J ⊕ Q) ℂ) (x₀ : σ → ℂ)
    (hBi : Function.Injective (B.map (eval x₀)).mulVec)
    (hB : M*B.map (eval x₀)=0) (hM : Function.Surjective M.mulVec)
    (P : MvPolynomial (σ ⊕ (Q × (J ⊕ Q))) ℂ)
    (hP : eval (Sum.elim x₀ (fun i => M i.1 i.2)) P ≠ 0) :
    ∃ C₀ : Matrix (J ⊕ Q) Q ℂ,
      Generic (fun x : σ → ℂ =>
        let A := fanQuotientBasis348 (B.map (eval x)) C₀
        A.det ≠ 0 ∧ eval (Sum.elim x (fun i => fanQuotientTail348 A⁻¹ i.1 i.2)) P ≠ 0) := by
  classical
  obtain ⟨C₀,hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hM
  let D := (fanQuotientBasis348 B (C₀.map C)).det
  let N : σ ⊕ (Q × (J ⊕ Q)) → MvPolynomial σ ℂ :=
    Sum.elim (fun j => X j * D)
      (fun i => fanQuotientTail348 (fanQuotientBasis348 B (C₀.map C)).adjugate i.1 i.2)
  let A (x : σ → ℂ) := fanQuotientBasis348 (B.map (eval x)) C₀
  have hDet (x : σ → ℂ) : eval x D = (A x).det := by
    rw [show D = _ from rfl, RingHom.map_det, RingHom.mapMatrix_apply, fan_quotient_basis_map348]
  have hRead (x : σ → ℂ) (hx : eval x D ≠ 0) :
      (fun i => eval x (N i) / eval x D) =
        Sum.elim x (fun i => fanQuotientTail348 (A x)⁻¹ i.1 i.2) := by
    funext i
    rcases i with j | ⟨q,v⟩
    · change eval x (X j * D) / eval x D = x j
      rw [map_mul,eval_X,mul_div_cancel_right₀ _ hx]
    · exact fan_quotient_chart_read348 B C₀ x q v
  have h₀ : (A x₀).det ≠ 0 := (fan_quotient_basis_unit350 _ C₀ M hBi hB hC).ne_zero
  have hr₀ : fanQuotientTail348 (A x₀)⁻¹ = M :=
    fan_quotient_chart_exact348 _ C₀ M hB hC h₀
  let H := fanRecordGuardNum286 D N P
  have hH : eval x₀ H ≠ 0 := by
    have hd : eval x₀ D ≠ 0 := (hDet x₀).symm ▸ h₀
    rw [show H = _ from rfl, fan_record_guard_clear286 D N P x₀ hd,hRead x₀ hd, hr₀,hDet]
    exact mul_ne_zero (pow_ne_zero _ h₀) hP
  refine ⟨C₀,D*H,mul_ne_zero (fun hz => h₀ (by rw [← hDet,hz,map_zero]))
    (fun hz => hH (by rw [hz,map_zero])),?_⟩
  intro x hx
  rw [map_mul] at hx
  have hd := left_ne_zero_of_mul hx
  refine ⟨(hDet x) ▸ hd,?_⟩
  have hn := right_ne_zero_of_mul hx
  rw [show H = _ from rfl, fan_record_guard_clear286 D N P x hd,hRead x hd] at hn
  exact right_ne_zero_of_mul hn

#print axioms fan_ambient_joint_guard374
end
end RectangularH3.FortyEight.SmallWide
