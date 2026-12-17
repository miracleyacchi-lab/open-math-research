import ProjectiveRecordCurve
/-! Affine dominance from the exact derivative and actual curves. -/
namespace RectangularH3.Projective
open Matrix Polynomial
noncomputable section
set_option linter.unusedSectionVars false

variable {K I W T V : Type*} [Field K] [Infinite K] [Fintype I] [Fintype W] [Fintype V]
    [DecidableEq I] [DecidableEq W] [Fintype T] [DecidableEq T]

def regularRecords (S : Matrix W I K) (A : Matrix I T K)
    (owners gauges : Matrix I I K → Prop) : Set (W×T → K) :=
  { y | ∃ B J G : Matrix I I K, ∃ F : Matrix W W K,
    B*J = 1 ∧ owners B ∧ gauges G ∧ (1+G).det ≠ 0 ∧ F.det ≠ 0 ∧
    ∀ w t, y (w,t) = (F * (S*J) * ((1 : Matrix I I K)+G) * A : Matrix W T K) w t }

theorem regular_record_dominance (p : ChartDirections K I W T V)
    (M : Matrix I I K) (hM : p.basis*M=1) (h : Function.Surjective (actualMatrix p M).mulVec)
    (owners gauges : Matrix I I K → Prop)
    (hO : ∀ z : V → K, ∃ B : Matrix I I K[X], pCoeff 0 B = p.basis ∧
      pCoeff 1 B = mix z p.owner ∧ ∀ t, owners (atParam B t))
    (hG : ∀ z : V → K, ∀ t : K, gauges (t • mix z p.gauge))
    (f : MvPolynomial (W×T) K) (hf : f ≠ 0) :
    ∃ y ∈ regularRecords p.selector p.domain owners gauges, MvPolynomial.eval y f ≠ 0 := by
  let R := p.selector*M*p.domain
  apply regular_fraction_separates (b:=fun i => R i.1 i.2) _ f hf
  intro v
  obtain ⟨z,hz⟩ := h v
  obtain ⟨B,h0,h1,ho⟩ := hO z
  have hM' : pCoeff 0 B*M=1 := by rw [h0,hM]
  have hd : B.det.eval 0 ≠ 0 := by
    rw [eval_det,← coeff0_eval,h0]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse hM)
  let g := (lineAtOne (mix z p.frame)).det * (lineAtOne (mix z p.gauge)).det
  have hg (t : K) : g.eval t =
      (1+t • mix z p.frame).det * (1+t • mix z p.gauge).det := by
    unfold g
    rw [eval_mul,eval_det,eval_det,atParam_line,atParam_line]
  refine ⟨fun i => recordN p B z i.1 i.2,B.det,g,hd,?_,?_,?_,?_⟩
  · rw [hg]
    simp
  · rintro ⟨w,t⟩
    rw [← coeff_zero_eq_eval_zero]
    exact congrFun (congrFun (recordN_zero p B M z hM') w) t
  · rintro ⟨w,t⟩
    have he := congrFun (congrFun (recordN_one p B M z hM' h1) w) t
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,mixed_action_entry,hz] at he
    exact he
  · intro t ht ht'
    rw [hg,mul_ne_zero_iff] at ht'
    rw [eval_det] at ht
    have hinv := Matrix.mul_nonsing_inv (atParam B t) (isUnit_iff_ne_zero.mpr ht)
    refine ⟨atParam B t,(atParam B t)⁻¹,t • mix z p.gauge,1+t • mix z p.frame,
      hinv,ho t,hG z t,ht'.2,ht'.1,?_⟩
    intro w s
    change atParam (recordN p B z) t w s / B.det.eval t = _
    rw [eval_recordN,numerator_spec _ _ _ hinv,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,eval_det,mul_div_cancel_left₀ _ ht]

#print axioms regular_record_dominance
end
end RectangularH3.Projective
