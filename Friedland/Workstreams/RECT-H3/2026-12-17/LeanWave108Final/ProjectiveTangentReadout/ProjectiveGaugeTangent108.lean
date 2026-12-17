import ProjectiveRadialActual108
/-! The allowable row gauges preserve the real two-arm pair tangent
at every selected pair, with no independently moving overlap cells. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false

variable {K H L C : Type*} [Field K] [Fintype H] [Fintype L] [Fintype C]
  [DecidableEq H] [DecidableEq L] [DecidableEq C]

def embedRow (h : H) (v : C → K) : Rim H L C → K :=
  fun (a,j) => if a = .inl h then v j else 0

def anchorArm (Y : Matrix C C K) (j : C) (u : Axis H L → K) : Rim H L C → K :=
  fun (a,i) => u a * Y i j

def rowBlock (G : Matrix (Rim H L C) (Rim H L C) K) (h : H) : Matrix C C K :=
  of fun i j => G (.inl h,i) (.inl h,j)

theorem gauge_row_action (es : H ↪ C) (Y : Matrix C C K)
    (G : Matrix (Rim H L C) (Rim H L C) K) (hG : allowedRows es Y G)
    (h : H) (v : C → K) :
    G *ᵥ embedRow (L:=L) h v = embedRow h (rowBlock G h *ᵥ v) := by
  classical
  funext ⟨a,j⟩
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_prod_type,Fintype.sum_sum_type,Finset.sum_comm
    (s:=Finset.univ) (t:=Finset.univ) (f:=fun i k => G (a,j) (.inl i,k) * embedRow h v (.inl i,k))]
  simp only [embedRow,Matrix.mulVec_apply_eq_sum,rowBlock,Matrix.of_apply,reduceCtorEq,
    Sum.inl.injEq,ite_false,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Finset.sum_const_zero,add_zero]
  by_cases ha : a = .inl h
  · subst a
    simp
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro k _
    rw [hG.1 (a,j) (.inl h,k) (by
      intro h' hh
      exact ha (hh.1.trans (congrArg Sum.inl (Sum.inl.inj hh.2)).symm)),zero_mul]

theorem gauge_column_arm_zero (es : H ↪ C) (Y : Matrix C C K)
    (G : Matrix (Rim H L C) (Rim H L C) K) (hG : allowedRows es Y G)
    (h : H) (u : Axis H L → K) :
    G *ᵥ anchorArm Y (es h) u = 0 := by
  classical
  funext ⟨a,j⟩
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_prod_type]
  change ∑ b, ∑ k, G (a,j) (b,k) * (u b * Y k (es h)) = 0
  simp only [mul_left_comm _ (u _),← Finset.mul_sum]
  cases a with
  | inl a =>
    rw [Finset.sum_eq_single (.inl a)]
    · rw [hG.2 a j h,mul_zero]
    · intro b _ hb
      have hj (k : C) := hG.1 (.inl a,j) (b,k) (by
        intro t ht
        exact hb (ht.2.trans (congrArg Sum.inl (Sum.inl.inj ht.1)).symm))
      simp only [hj,zero_mul,Finset.sum_const_zero,mul_zero]
    · simp
  | inr a =>
    have hz (b : Axis H L) (k : C) := hG.1 (.inr a,j) (b,k) (by simp)
    simp only [hz,zero_mul,Finset.sum_const_zero,mul_zero]

def pairVelocity (es : H ↪ C) (Y : Matrix C C K) (h : H)
    (u : Axis H L → K) (v : C → K) : Rim H L C → K :=
  anchorArm Y (es h) u + embedRow h v

theorem gauge_pair_velocity (es : H ↪ C) (Y : Matrix C C K)
    (G : Matrix (Rim H L C) (Rim H L C) K) (hG : allowedRows es Y G)
    (h : H) (u : Axis H L → K) (v : C → K) :
    (1+G) *ᵥ pairVelocity es Y h u v = pairVelocity es Y h u ((1+rowBlock G h)*ᵥ v) := by
  rw [pairVelocity,pairVelocity,Matrix.mulVec_add,Matrix.add_mulVec,Matrix.add_mulVec,
    Matrix.one_mulVec,Matrix.one_mulVec,gauge_column_arm_zero es Y G hG,add_zero,
    gauge_row_action es Y G hG,Matrix.add_mulVec,Matrix.one_mulVec]
  funext ⟨a,j⟩
  by_cases ha : a = .inl h <;> simp [embedRow,ha]

theorem gauge_arm_row_onto (es : H ↪ C) (Y : Matrix C C K)
    (G : Matrix (Rim H L C) (Rim H L C) K) (hG : allowedRows es Y G)
    (hI : (1+G).det ≠ 0) (h : H) :
    Function.Surjective (1+rowBlock G h).mulVec := by
  apply Matrix.mulVec_surjective_iff_isUnit.mpr
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have hi : Function.Injective (1+G).mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hI))
  intro v w hv
  have hf z : (1+G) *ᵥ embedRow h z = embedRow h ((1+rowBlock G h)*ᵥ z) := by
    have h0 : anchorArm (H:=H) (L:=L) Y (es h) 0 = 0 := by
      funext ⟨a,i⟩
      simp [anchorArm]
    simpa [pairVelocity,h0] using gauge_pair_velocity es Y G hG h 0 z
  have hh := hi (show (1+G) *ᵥ embedRow h v = (1+G) *ᵥ embedRow h w by
    rw [hf,hf,hv])
  funext j
  simpa [embedRow] using congrFun hh (.inl h,j)

theorem gauge_preserves_pair_velocity_set (es : H ↪ C) (Y : Matrix C C K)
    (G : Matrix (Rim H L C) (Rim H L C) K) (hG : allowedRows es Y G)
    (hI : (1+G).det ≠ 0) (h : H) :
    { x | ∃ u v, (1+G) *ᵥ pairVelocity es Y h u v = x } =
    { x | ∃ u v, pairVelocity es Y h u v = x } := by
  ext x
  change (∃ u v,(1+G) *ᵥ pairVelocity es Y h u v = x) ↔
    (∃ u v,pairVelocity es Y h u v = x)
  constructor
  · rintro ⟨u,v,hv⟩
    exact ⟨u,_,(gauge_pair_velocity es Y G hG h u v).symm.trans hv⟩
  · rintro ⟨u,v,rfl⟩
    obtain ⟨w,hw⟩ := gauge_arm_row_onto es Y G hG hI h v
    refine ⟨u,w,?_⟩
    rw [gauge_pair_velocity es Y G hG,show (1+rowBlock G h)*ᵥw=v from hw]

#print axioms gauge_pair_velocity
#print axioms gauge_preserves_pair_velocity_set
end
end RectangularH3.Projective
