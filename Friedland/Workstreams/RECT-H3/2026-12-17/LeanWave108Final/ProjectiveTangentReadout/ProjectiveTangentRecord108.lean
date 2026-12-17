import ProjectiveGaugeTangent108
/-! Read an individual (projective) pair tangent from the same shared
record. Restoring the marked cells by zero does not add directions. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false

variable {K H L C W R : Type*} [Field K] [Fintype H] [Fintype L] [Fintype C] [Fintype W]
  [DecidableEq H] [DecidableEq L] [DecidableEq C]

def columnLabels (es : H ↪ C) (h : H) : Axis H L → RecordDomain H L C :=
  Sum.elim (fun a => .inl (a,es h)) (fun a => .inr (a,h))

def pairSlots (es : H ↪ C) (h : H) : Axis H L ⊕ C → RecordDomain H L C :=
  Sum.elim (columnLabels es h) (fun j => .inl (h,j))

theorem section_pair_velocity (es : H ↪ C) (Y : Matrix C C K) (h : H)
    (u : Axis H L → K) (v : C → K) :
    (recordSection es Y).submatrix id (pairSlots es h) *ᵥ Sum.elim u v =
      pairVelocity (L:=L) es Y h u (Y *ᵥ v) := by
  classical
  funext ⟨a,j⟩
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [pairSlots,columnLabels,Sum.elim_inl,Sum.elim_inr,recordSection,Matrix.of_apply,
    Matrix.submatrix_apply,id_eq,pairVelocity,anchorArm,embedRow,Pi.add_apply,
    Matrix.mulVec_apply_eq_sum]
  have hv : ∑ x, (if a = Sum.inl h then Y j x else 0) * v x =
      if a = Sum.inl h then ∑ x,Y j x * v x else 0 := by
    by_cases ha : a = Sum.inl h <;> simp [ha]
  rw [hv]
  cases a with
  | inl a =>
    simp only [Sum.inl.injEq,reduceCtorEq,ite_false,zero_mul,Finset.sum_const_zero,add_zero,
      ite_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [mul_comm]
  | inr a =>
    simp only [Sum.inr.injEq,reduceCtorEq,ite_false,zero_mul,Finset.sum_const_zero,zero_add,
      add_zero,ite_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [mul_comm]

def radialRestored (es : H ↪ C) (z : W × Retained (radialMarks (L:=L) es) → K) :
    Matrix W (RecordDomain H L C) K := by
  classical
  exact of fun w t => if ht : t ∈ Set.range (radialMarks es) then 0 else z (w,⟨t,ht⟩)

def restoredPair (es : H ↪ C) (z : W × Retained (radialMarks (L:=L) es) → K) (h : H) :
    Matrix W (Axis H L ⊕ C) K :=
  (radialRestored es z).submatrix id (pairSlots es h)

private theorem restored_comp (es : H ↪ C) (Y : Matrix C C K)
    (G : Matrix (Rim H L C) (Rim H L C) K) (S : Matrix W (Rim H L C) K)
    (hG : allowedRows es Y G) (hmark : S * markedProducts (L:=L) es Y = 0)
    (z : W × Retained (radialMarks (L:=L) es) → K)
    (hz : ∀ w t, z (w,t) = (S*(1+G)*retainedSection (L:=L) es Y :
      Matrix W (Retained (radialMarks (L:=L) es)) K) w t) :
    radialRestored es z = S*(1+G)*recordSection es Y := by
  classical
  ext w t
  by_cases hm : t ∈ Set.range (radialMarks es)
  · obtain ⟨h,rfl⟩ := hm
    have hh : (S*(1+G)*recordSection es Y : Matrix W (RecordDomain H L C) K).submatrix id
        (radialMarks es) = 0 := by
      rw [Matrix.mul_assoc,Matrix.submatrix_mul _ _ id id _ Function.bijective_id,
        Matrix.submatrix_id_id,Matrix.submatrix_mul _ _ id id _ Function.bijective_id,
        Matrix.submatrix_id_id]
      exact (congrArg (S*·) (allowed_preserve_marked es Y G hG)).trans hmark
    have hm' : radialMarks (L:=L) es h ∈ Set.range (radialMarks es) := ⟨h,rfl⟩
    simpa [radialRestored,hm'] using (congrArg
      (fun M : Matrix W H K => M w h) hh).symm
  · have hh := hz w ⟨t,hm⟩
    have he : S*(1+G)*retainedSection (L:=L) es Y =
        (S*(1+G)*recordSection es Y : Matrix W (RecordDomain H L C) K).submatrix id
          (fun t : Retained (radialMarks (L:=L) es) => t.val) := by
      unfold retainedSection
      rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id,Matrix.submatrix_id_id]
    rw [he] at hh
    change z (w,⟨t,hm⟩) = (S*(1+G)*recordSection es Y :
      Matrix W (RecordDomain H L C) K) w t at hh
    simpa only [radialRestored,Matrix.of_apply,dif_neg hm] using hh

/-- Both sets are over the one common actual quotient. Vectors in the
left hand set are obtained purely by reading cells of the joint record. -/
theorem restored_pair_exact (es : H ↪ C) (Y : Matrix C C K) (hY : Y.det ≠ 0)
    (G : Matrix (Rim H L C) (Rim H L C) K) (S : Matrix W (Rim H L C) K)
    (hG : allowedRows es Y G) (hI : (1+G).det ≠ 0) (hmark : S * markedProducts (L:=L) es Y = 0)
    (z : W × Retained (radialMarks (L:=L) es) → K)
    (hz : ∀ w t, z (w,t) = (S*(1+G)*retainedSection (L:=L) es Y :
      Matrix W (Retained (radialMarks (L:=L) es)) K) w t)
    (h : H) :
    Set.range (restoredPair es z h).mulVec =
      { x | ∃ u v, S *ᵥ pairVelocity (L:=L) es Y h u v = x } := by
  classical
  have hS : restoredPair es z h =
      S*(1+G)*(recordSection es Y).submatrix id (pairSlots es h) := by
    unfold restoredPair
    rw [restored_comp es Y G S hG hmark z hz,
      Matrix.submatrix_mul _ _ id id _ Function.bijective_id,Matrix.submatrix_id_id]
  have hA (u : Axis H L → K) (v : C → K) :
      restoredPair es z h *ᵥ Sum.elim u v = S *ᵥ
        pairVelocity (L:=L) es Y h u ((1+rowBlock G h)*ᵥ (Y*ᵥv)) := by
    rw [hS,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      section_pair_velocity,gauge_pair_velocity es Y G hG]
  ext x
  change (∃ w,(restoredPair es z h) *ᵥ w = x) ↔ _
  constructor
  · rintro ⟨w,rfl⟩
    have hw : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
      funext s
      cases s <;> rfl
    nth_rw 1 [hw]
    refine ⟨_,_,(hA (w ∘ Sum.inl) (w ∘ Sum.inr)).symm⟩
  · rintro ⟨u,v,rfl⟩
    have hy := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hY))
    obtain ⟨v',hv'⟩ := gauge_arm_row_onto es Y G hG hI h v
    obtain ⟨w,hw⟩ := hy v'
    refine ⟨Sum.elim u w,?_⟩
    rw [hA,show Y *ᵥ w = v' from hw,show (1+rowBlock G h) *ᵥ v'=v from hv']

/-- A single actual two-factor quotient realizes all selected marked pair
tangent subspaces read from a descended record, including shared cells. -/
theorem descended_actual_tangent_record (es : H ↪ C) (sel : R ↪ Rim H L C)
    (Y : Matrix C C K) (hY : Y.det ≠ 0)
    (z : W × Retained (radialMarks (L:=L) es) → K)
    (hz : z ∈ descendedRecordSet es sel Y W) :
    ∃ B J : Matrix (Rim H L C) (Rim H L C) K, ∃ S : Matrix W (Rim H L C) K,
      B*J = 1 ∧ productColumns sel B ∧ Function.Surjective S.mulVec ∧
      (∀ v, S *ᵥ v = 0 ↔ ∃ (s : Rim H L C → K) (u : H → K),
        (∀ i, i ∉ Set.range sel → s i=0) ∧ B *ᵥ s + markedProducts (L:=L) es Y *ᵥ u = v) ∧
      ∀ h, Set.range (restoredPair es z h).mulVec =
        { x | ∃ u v, S *ᵥ pairVelocity (L:=L) es Y h u v = x } := by
  classical
  obtain ⟨B,J,G,S,hBJ,hprod,hS,hker,hG,hI,hz'⟩ := hz
  refine ⟨B,J,S,hBJ,hprod,hS,hker,?_⟩
  have hmark : S * markedProducts (L:=L) es Y = 0 := by
    ext w h
    have hs := (hker (markedProducts (L:=L) es Y *ᵥ Pi.single h 1)).mpr
      ⟨0,Pi.single h 1,by simp,by simp⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hs
    exact congrFun hs w
  exact restored_pair_exact es Y hY G S hG hI hmark z hz'

#print axioms descended_actual_tangent_record
#print axioms restored_pair_exact
end
end RectangularH3.Projective
