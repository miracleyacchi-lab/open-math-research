import CoreFanRecordDensity302
import CoreFanRecordJacobian286
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Matrix
open scoped BigOperators Topology

private theorem fan_poly_strict_partial303 {σ : Type*} [Fintype σ] [DecidableEq σ]
    (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    ∃ A : (σ → ℂ) →L[ℂ] ℂ,
      HasStrictFDerivAt (fun y => eval y P) A x ∧
        ∀ j, A (Pi.single j 1) = eval x (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_, ?_⟩
    · simpa only [eval_C] using hasStrictFDerivAt_const (𝕜 := ℂ) c x
    · simp
  | add p q hp hq =>
    obtain ⟨A,ha,hA⟩ := hp
    obtain ⟨B,hb,hB⟩ := hq
    exact ⟨A+B, by simpa only [map_add,Pi.add_def] using ha.add hb,
      fun j => by simp only [_root_.add_apply,hA,hB,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨A,ha,hA⟩ := hp
    refine ⟨eval x p • ContinuousLinearMap.proj i + x i • A, ?_, fun j => ?_⟩
    · simpa only [map_mul,eval_X, Pi.mul_def] using ha.mul (hasStrictFDerivAt_apply i x)
    · simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul,hA,pderiv_mul,map_add,map_mul,eval_X]
      rw [add_comm, mul_comm (x i)]
      by_cases he : i = j
      · subst i
        simp
      · simp [Pi.single_eq_of_ne he, pderiv_X_of_ne he]

/-- Match the actual rational chart's strict derivative to the already
checked formal matrix. The right hand map uses the literal record. -/
theorem fan_rational_record_strictJac303 {σ τ : Type*}
    [Fintype σ] [Fintype τ]
    (D : MvPolynomial σ ℂ) (A : τ → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hD : eval x D ≠ 0) :
    ∃ J : (σ → ℂ) →L[ℂ] (τ → ℂ),
      HasStrictFDerivAt (fun y i => eval y (A i) / eval y D) J x ∧
      (∀ v, J v = (Matrix.of fun i j => fanRecordJac286 D A x i j) *ᵥ v) ∧
      ∀ᶠ z in 𝓝 x, eval z D ≠ 0 := by
  classical
  obtain ⟨E,he,hE⟩ := fan_poly_strict_partial303 x D
  have hav (i : τ) := fan_poly_strict_partial303 x (A i)
  choose S hS hp using hav
  let Einv : (σ → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ (-(eval x D ^ 2)⁻¹)).comp E
  have hInv : HasStrictFDerivAt (fun y => (eval y D)⁻¹) Einv x :=
    (hasStrictFDerivAt_inv hD).comp x he
  let f (i : τ) := eval x (A i) • Einv + (eval x D)⁻¹ • S i
  let J := ContinuousLinearMap.pi f
  have hj : HasStrictFDerivAt (fun y i => eval y (A i) / eval y D) J x :=
    hasStrictFDerivAt_pi.mpr (fun i => by
      simpa only [div_eq_mul_inv,Pi.mul_def] using (hS i).mul hInv)
  refine ⟨J,hj,fun v => ?_,he.hasFDerivAt.continuousAt.eventually_ne hD⟩
  have hs (j : σ) (i : τ) : f i (Pi.single j 1) = fanRecordJac286 D A x i j := by
    simp only [f,Einv,_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul,hE,hp,fanRecordJac286]
    field_simp [hD]
    ring
  have hv : v = ∑ j, v j • (Pi.single j 1 : σ → ℂ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  ext i
  change f i v = _
  conv_lhs => rw [hv]
  simp only [map_sum,map_smul,smul_eq_mul,hs,Matrix.mulVec,dotProduct,Matrix.of_apply,mul_comm]

theorem fan_rational_record_dense_of_jac303 {σ τ : Type*} [Fintype σ] [Fintype τ]
    (D : MvPolynomial σ ℂ) (A : τ → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hD : eval x D ≠ 0)
    (hJ : Function.Surjective (Matrix.of fun i j => fanRecordJac286 D A x i j).mulVec) :
    ∀ P : MvPolynomial τ ℂ, P ≠ 0 →
      ∃ z, eval z D ≠ 0 ∧ eval (fun i => eval z (A i) / eval z D) P ≠ 0 := by
  obtain ⟨J,hder,hEq,hNear⟩ := fan_rational_record_strictJac303 D A x hD
  have hS : Function.Surjective J := fun y => by
    obtain ⟨v,hv⟩ := hJ y
    exact ⟨v,(hEq v).trans hv⟩
  exact fan_record_dense_of_surjective_seed302 _ x D hNear J
    (LinearMap.range_eq_top.mpr hS) hder

#print axioms fan_rational_record_strictJac303
#print axioms fan_rational_record_dense_of_jac303
end RectangularH3.FortyEight.SmallWide
