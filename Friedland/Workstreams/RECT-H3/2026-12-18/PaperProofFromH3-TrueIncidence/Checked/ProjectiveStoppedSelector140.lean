import ProjectiveFullContactRankOne140

/-! Exact choice of the selected stopped form from kernel dimension ≥ 2,
followed by literal two-arm horizontal annihilation. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Infinite K] in
private theorem coordinate_dual_read140 (g : Module.Dual K (C → K)) (v : C → K) :
    (fun j => g (Pi.single j (1:K))) ⬝ᵥ v = g v := by
  classical
  have hv : ∑ i, v i • Pi.single i (1:K) = v := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]
  conv_rhs => rw [← hv,map_sum]
  simp only [map_smul,dotProduct,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

omit [Infinite K] [DecidableEq C] in
theorem stopped_coefficient_selector140 (Q : Submodule K (C → K)) (z : C → K)
    (hQ : 1 < finrank K Q) :
    ∃ e ∈ Q, ∃ l : C → K, l ⬝ᵥ e=1 ∧ l ⬝ᵥ z=0 := by
  classical
  have h : ¬ Q ≤ K ∙ z := by
    intro h
    have hle := Submodule.finrank_mono h
    have hh : finrank K (K ∙ z) ≤ 1 := le_trans (finrank_span_le_card {z}) (by simp)
    omega
  have h' : ∃ e ∈ Q, e ∉ K ∙ z := by
    by_contra! hh
    exact h hh
  obtain ⟨e,he,hes⟩ := h'
  have hnot : ¬ ∀ q ∈ (K ∙ z).dualAnnihilator, q e=0 := by
    rwa [Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  push Not at hnot
  obtain ⟨q,hq,hqe⟩ := hnot
  have hz : q z=0 := (Submodule.mem_dualAnnihilator _).mp hq z
    (Submodule.mem_span_singleton_self z)
  let q' := (q e)⁻¹ • q
  refine ⟨e,he,fun j => q' (Pi.single j 1),?_,?_⟩
  · rw [coordinate_dual_read140]
    simp [q',hqe]
  · rw [coordinate_dual_read140]
    simp [q',hz]

omit [Infinite K] in
private theorem transpose_mulVec_dot140 {J U : Type*} [Fintype J] [Fintype U]
    (L : Matrix U J K) (u : U → K) (v : J → K) :
    (L.transpose *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (L *ᵥ v) := by
  classical
  rw [dotProduct_mulVec]
  congr 1
  funext j
  change (∑ i, L i j*u i) = ∑ i, u i*L i j
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- If the actual selected kernel has the expected two independent
directions, full-support stopped-marker annihilation follows without
postulating the existence of rank-one motion or a stopped arc. -/
theorem full_contact_stopped_annihilator140
    (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (f : Matrix ((A × B) × C) Unit K) (i : I)
    (hRank : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K),
      (actualJacobian139 x' y' z').rank ≤ (actualJacobian139 x y z).rank)
    (hf : actualJacobian139 x y z*f=0)
    (hMark : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K)
      (s : Matrix ((A × B) × C) Unit K),
      (actualJacobian139 x' y' z').rank = (actualJacobian139 x y z).rank →
      actualJacobian139 x' y' z'*s=0 →
      (markerTest140 (x' i) (y' i)*conormalMatrix139 s).rank ≤
      (markerTest140 (x i) (y i)*conormalMatrix139 f).rank)
    (hDim : 1 < finrank K (LinearMap.ker
      (markerTest140 (x i) (y i)*conormalMatrix139 f).mulVecLin))
    (u : (A ⊕ B) → K)
    (hu : ∀ v : C → K,
      ((markerTest140 (x i) (y i)).transpose *ᵥ u) ⬝ᵥ
        ((conormalMatrix139 f) *ᵥ v)=0)
    (G : A × B → K)
    (hRadial : ∀ j, (∑ a : A, ∑ b : B, x j a*y j b*G (a,b))=0)
    (hContact : ∀ j, ∀ w ∈ actualPairContact139 (x j) (y j) (z j) f, G ⬝ᵥ w=0) :
    ((markerTest140 (x i) (y i)).transpose *ᵥ u) ⬝ᵥ G=0 := by
  classical
  obtain ⟨e,he,l,hl,hz⟩ := stopped_coefficient_selector140 _ (z i) hDim
  obtain ⟨v,hv⟩ := full_contact_rank_one_stopped140
    x y z f i hRank hf hMark l e hl hz (LinearMap.mem_ker.mp he) G hRadial hContact
  change (markerTest140 (x i) (y i)*conormalMatrix139 f) *ᵥ v =
      markerTest140 (x i) (y i) *ᵥ G at hv
  rw [← Matrix.mulVec_mulVec] at hv
  rw [transpose_mulVec_dot140,← hv,← transpose_mulVec_dot140,hu]

#print axioms full_contact_stopped_annihilator140
end
end RectangularH3.Projective
