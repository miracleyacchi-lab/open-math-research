import ProjectiveStoppedSelector140

/-! The full-support horizontal contact identity in actual pair
coordinates, keeping the literal radial span before passage to the quotient. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem eval_support_product139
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

omit [Infinite K] [Fintype I] [DecidableEq I] in
theorem literal_radial_annihilates140 (x : I → A → K) (y : I → B → K)
    (z : I → C → K) (f : Matrix ((A × B) × C) Unit K)
    (hf : actualJacobian139 x y z * f = 0) (i : I) :
    (fun p : A × B => x i p.1*y i p.2) ∈ pairSupportPerp139 f := by
  classical
  intro e
  have hEntry (c : C) : ∑ p : A × B, (x i p.1*y i p.2)*f (p,c) () = 0 := by
    have hz := congrFun (congrFun hf (i, Sum.inr (Sum.inr c))) ()
    simp only [Matrix.mul_apply, actualJacobian139, Matrix.of_apply,
      Matrix.zero_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at hz ⊢
    exact hz
  change (fun p : A × B => x i p.1*y i p.2) ⬝ᵥ
      ((conormalMatrix139 f) *ᵥ e) = 0
  simp only [dotProduct, Matrix.mulVec, conormalMatrix139, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have hh : (∑ p : A × B, x i p.1*y i p.2*(f (p,j) ()*e j)) =
      (∑ p : A × B, x i p.1*y i p.2*f (p,j) ())*e j := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hh,hEntry,zero_mul]

omit [Infinite K] in
private theorem pair_dual_read140 (g : Module.Dual K (A × B → K)) (v : A × B → K) :
    (fun j => g (Pi.single j (1:K))) ⬝ᵥ v = g v := by
  classical
  have hv : ∑ i, v i • Pi.single i (1:K) = v := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]
  conv_rhs => rw [← hv,map_sum]
  simp only [map_smul,dotProduct,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- This is the prequotient form of (T_i\cap S=B_i). The exact raw
span includes the pair radials; the intersection is with the raw
two-arm range and the actual support orthogonal. -/
theorem actual_full_contact_horizontal140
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
      (markerTest140 (x i) (y i)*conormalMatrix139 f).mulVecLin)) :
    LinearMap.range (markerTest140 (x i) (y i)).transpose.mulVecLin ⊓
      (actualPairContactSum139 x y z f ⊔ actualRadialSpan139 x y) =
    LinearMap.range (markerTest140 (x i) (y i)).transpose.mulVecLin ⊓
      pairSupportPerp139 f := by
  classical
  apply le_antisymm
  · apply inf_le_inf_left
    apply sup_le
    · apply Submodule.span_le.mpr
      intro p hp
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hp
      obtain ⟨_,_,_,hB,_⟩ := hj
      intro e
      rw [← eval_support_product139]
      exact hB e
    · apply Submodule.span_le.mpr
      rintro p ⟨j,rfl⟩
      exact literal_radial_annihilates140 x y z f hf j
  · rintro w ⟨⟨u,rfl⟩,hu⟩
    refine ⟨LinearMap.mem_range_self _ _,?_⟩
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro q hq
    let G := fun j : A × B => q (Pi.single j 1)
    change q ((markerTest140 (x i) (y i)).transpose *ᵥ u) = 0
    rw [← pair_dual_read140 q,dotProduct_comm]
    apply full_contact_stopped_annihilator140 x y z f i hRank hf hMark hDim u hu G
    · intro j
      have hr : (fun p : A × B => x j p.1*y j p.2) ∈ actualRadialSpan139 x y :=
        Submodule.subset_span ⟨j,rfl⟩
      have hqr := (Submodule.mem_dualAnnihilator _).mp hq _
         (Submodule.mem_sup_right hr)
      rw [← pair_dual_read140 q,dotProduct,Fintype.sum_prod_type] at hqr
      rw [← hqr]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      change _ = G (a,b)*(x j a*y j b)
      ring
    · intro j p hp
      have hC : p ∈ actualPairContactSum139 x y z f :=
        Submodule.subset_span (Set.mem_iUnion.mpr ⟨j,hp⟩)
      rw [show G ⬝ᵥ p = q p from pair_dual_read140 q p]
      exact (Submodule.mem_dualAnnihilator _).mp hq _ (Submodule.mem_sup_left hC)

#print axioms actual_full_contact_horizontal140
end
end RectangularH3.Projective
