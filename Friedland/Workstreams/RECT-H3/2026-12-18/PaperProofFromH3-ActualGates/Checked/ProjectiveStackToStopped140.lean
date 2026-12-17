import ProjectiveRelationRankTest140

/-! Close the literal stopped gate from a genuine stacked-rank lower-open
test on the very same actual marked configuration. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem actual_eval_support_product140
    (f : Matrix ((A × B) × C) Unit K) (w : A × B → K) (e : C → K) :
    tensorEval139 f w e = w ⬝ᵥ ((conormalMatrix139 f) *ᵥ e) := by
  classical
  simp only [tensorEval139,dotProduct,Fintype.sum_prod_type,Matrix.col,Matrix.transpose_apply,
    conormalMatrix139,Matrix.of_apply,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

omit [Infinite K] in
theorem marker_test_transpose_pair140 (x : A → K) (y : B → K)
    (ua : A → K) (ub : B → K) :
    (markerTest140 x y).transpose *ᵥ (Sum.elim ua ub) = pairTangent139 x y ua ub := by
  classical
  funext ⟨a,b⟩
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type, Matrix.transpose_apply,
    markerTest140, Matrix.of_apply,pairTangent139, Sum.elim_inl,Sum.elim_inr,
    ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem stopped_gate_of_actual_stack140
    (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (f : Matrix ((A × B) × C) Unit K) (i : I)
    (hRank : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K),
      (actualJacobian139 x' y' z').rank ≤ (actualJacobian139 x y z).rank)
    (hf : actualJacobian139 x y z*f=0)
    (hSupp : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K)
      (g : Matrix ((A × B) × C) Unit K),
      (actualJacobian139 x' y' z').rank = (actualJacobian139 x y z).rank →
      actualJacobian139 x' y' z' * g = 0 →
      (conormalMatrix139 g).rank ≤ (conormalMatrix139 f).rank)
    (hLong : finrank K ((LinearMap.range (markerTest140 (x i) (y i)).transpose.mulVecLin).map
       (actualRadialSpan139 x y).mkQ) < Fintype.card C)
    (hStack : let F := (actualJacobian139 x y z).transpose.mulVecLin
      let X := relationPairLinear140 (C:=C) x y i
      let G := radialLinear140 x y
      (actualJacobian139 x y z).rank + finrank K (actualRadialSpan139 x y) <
      finrank K (LinearMap.range ((F.comp (LinearMap.fst K _ _)).prod (X.coprod G)))) :
    1 < finrank K (LinearMap.ker
      (markerTest140 (x i) (y i)*conormalMatrix139 f).mulVecLin) := by
  classical
  obtain ⟨u,hu,hn⟩ := (actual_nonradial_stack_rank140 x y z i).mpr hStack
  have hRad : actualRadialSpan139 x y ≤ pairSupportPerp139 f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact literal_radial_annihilates140 x y z f hf j
  apply stopped_kernel_gate_of_horizontal_vector140
    (actualRadialSpan139 x y) f hRad (x i) (y i) hLong (relationPair140 x y u i)
  · refine ⟨Sum.elim (fun a => u (i,.inl a)) (fun b => u (i,.inr (.inl b))),?_⟩
    exact marker_test_transpose_pair140 _ _ _ _
  · have hContact := actual_moving_pair_contact139 x y z f hf hRank hSupp
      0 0 u (by simp) (by simp) (by rw [hu]; funext q; simp)
    intro e
    rw [← actual_eval_support_product140]
    exact hContact.1 i e
  · exact hn

#print axioms stopped_gate_of_actual_stack140
end
end RectangularH3.Projective
