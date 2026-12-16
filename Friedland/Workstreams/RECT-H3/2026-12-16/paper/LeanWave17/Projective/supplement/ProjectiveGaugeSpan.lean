import ProjectiveCommonRaw

/-! Gauge parameters are a complete basis of legal row velocities,
not a rank surrogate. The omitted rows of the common adjugate
span every functional fixing the selected marks. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K C H L : Type*} [Field K] [Fintype C] [Fintype H]
  [DecidableEq C] [DecidableEq H] [DecidableEq L]

theorem adjugate_complement_spans (e : H↪C) (Y : Matrix C C K)
    (hY : Y.det≠0) (ψ : C→K) (hψ : ∀ h, ∑ j, ψ j*Y j (e h)=0) :
    ∃ z : Retained e→K, ∀ j, ψ j = ∑ r, z r * Y.adjugate r.val j := by
  let ξ := ψ ᵥ* Y
  have hs : ξ ᵥ* Y.adjugate = Y.det • ψ := by
    unfold ξ
    rw [Matrix.vecMul_vecMul,Matrix.mul_adjugate,Matrix.vecMul_smul,Matrix.vecMul_one]
  have hz (h : H) : ξ (e h)=0 := hψ h
  refine ⟨fun r => Y.det⁻¹ * ξ r.val,?_⟩
  intro j
  have hsum : ∑ r : Retained e, ξ r.val * Y.adjugate r.val j =
      ∑ i, ξ i * Y.adjugate i j := by
    rw [← (splitChart e).sum_comp (fun i => ξ i*Y.adjugate i j),Fintype.sum_sum_type]
    have h0 : (∑ h, ξ (splitChart e (.inr h)) * Y.adjugate (splitChart e (.inr h)) j) = 0 := by
      simp [hz]
    rw [h0,add_zero]
    rfl
  have he : (∑ i, ξ i * Y.adjugate i j)=Y.det*ψ j := congrFun hs j
  calc
    ψ j = Y.det⁻¹ * (Y.det*ψ j) := by rw [← mul_assoc,inv_mul_cancel₀ hY,one_mul]
    _ = Y.det⁻¹ * (∑ i, ξ i * Y.adjugate i j) := by rw [he]
    _ = _ := by rw [← hsum,Finset.mul_sum]; simp_rw [mul_assoc]

theorem legal_gauge_generated (e : H↪C) (Y : Matrix C C K)
    (hY : Y.det≠0) (ψ : C→K) (hψ : ∀ h, ∑ j, ψ j*Y j (e h)=0)
    (l : C) (a : Axis H L) :
    ∃ z : Retained e→K, gaugeColumn l a ψ =
      ∑ r, z r • gaugeColumn l a (fun t => Y.adjugate r.val t) := by
  obtain ⟨z,hz⟩ := adjugate_complement_spans e Y hY ψ hψ
  refine ⟨z,?_⟩
  ext i j
  by_cases h : i=(a,l) ∧ j.1=a
  · simpa [gaugeColumn,h,Matrix.sum_apply,smul_eq_mul] using hz j.2
  · simp [gaugeColumn,h,Matrix.sum_apply]

#print axioms adjugate_complement_spans
#print axioms legal_gauge_generated
end
end RectangularH3.Projective
