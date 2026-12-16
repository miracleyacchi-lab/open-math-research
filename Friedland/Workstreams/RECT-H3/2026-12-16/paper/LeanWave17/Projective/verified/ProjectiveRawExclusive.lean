import ProjectiveRawChart

/-! The concrete projective chart enforces output exclusivity. No
simultaneous independence of incompatible witnesses is presumed. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K H L C X : Type*} [Field K] [Fintype C] [DecidableEq C]
  [Fintype H] [Fintype L] [DecidableEq H] [DecidableEq L]
  [Fintype X] [DecidableEq X]
  {O D : C → Type*} [∀ j,Fintype (D j)] [∀ j,DecidableEq (D j)]

theorem quotient_mul_blocks (F : ∀ j,Matrix (D j) X K) (B : C→Matrix X X K) :
    blockQuotient F * blockDiagonal B = blockQuotient (fun j => F j*B j) := by
  unfold blockQuotient
  rw [reindex_apply,reindex_apply]
  change (blockDiagonal' F).submatrix (Equiv.refl _) (cells X C).symm *
    (blockDiagonal' B).submatrix (cells X C).symm (cells X C).symm = _
  rw [submatrix_mul_equiv,← blockDiagonal'_mul]
  rfl

def frameSelect (e : ∀ j,O j⊕D j≃Axis H L) (B : ∀ j,Matrix (D j) (D j) K)
    (j : C) : Matrix (D j) (Axis H L) K :=
  B j * (Matrix.of (fun d a => if a=e j (.inr d) then 1 else 0) : Matrix (D j) (Axis H L) K)

theorem selector_blocks (e : ∀ j,O j⊕D j≃Axis H L) (B : ∀ j,Matrix (D j) (D j) K) :
    chartSelector e B = blockQuotient (frameSelect e B) := by
  ext ⟨j,d⟩ z
  exact (quotient_entry (frameSelect e B) j d z).symm

theorem output_frame_zero {X : Type*}
    (Q : Matrix (Outputs D) X K) (j l : C) (h : j≠l) (d : D j) (e : D l) (w : Outputs D) (x : X) :
    (elementaryFrame (R:=K) l e w * Q) ⟨j,d⟩ x = 0 := by
  classical
  have hn : (⟨j,d⟩ : Outputs D) ≠ ⟨l,e⟩ := fun he => h (congrArg Sigma.fst he)
  simp [Matrix.mul_apply,elementaryFrame,hn]

/-- Actual source: one common family of block bases, selected basis,
output frames, and their legal velocities. The complement-coordinates
of the selected basis are exactly the legal gauge parameters. -/
theorem raw_exclusive (es : H↪C) (eb : ∀ j,O j⊕D j≃Axis H L)
    (p : ChartInputs H L C K D) (J : C→Matrix (Axis H L) (Axis H L) K) :
    Exclusive (actualMatrix (rawChart es eb p) (blockDiagonal J)) := by
  classical
  let Q := (rawChart es eb p).selector * blockDiagonal J
  have hQ : Q = blockQuotient (fun j => frameSelect eb p.2.2 j * J j) := by
    change chartSelector eb p.2.2 * blockDiagonal J = _
    rw [selector_blocks,quotient_mul_blocks]
  intro j l hj d t u
  change actualDirection (rawChart es eb p) (blockDiagonal J) ⟨l,u⟩ ⟨j,d⟩ t=0
  unfold actualDirection
  apply Finset.sum_eq_zero
  intro s _
  change ((rawChart es eb p).frame ⟨l,u⟩*Q - Q*(rawChart es eb p).owner ⟨l,u⟩ * blockDiagonal J +
    Q*(rawChart es eb p).gauge ⟨l,u⟩) ⟨j,d⟩ s * _=0
  rw [hQ]
  let F := fun j => frameSelect eb p.2.2 j * J j
  change ((rawChart es eb p).frame ⟨l,u⟩*blockQuotient F -
    blockQuotient F*(rawChart es eb p).owner ⟨l,u⟩*blockDiagonal J +
    blockQuotient F*(rawChart es eb p).gauge ⟨l,u⟩) ⟨j,d⟩ s * _=0
  rcases u with w|o|o|g
  · simp [rawChart,output_frame_zero _ j l hj]
  · dsimp only [rawChart,Sum.elim_inr,Sum.elim_inl]
    have h0 := moving_target_zero F (blockDiagonal J) (eb l (.inl o.1),l)
      (Pi.single o.2 1) l j hj d s
    rw [Matrix.neg_apply] at h0
    simp [oneSlot_literal,h0]
  · dsimp only [rawChart,Sum.elim_inr,Sum.elim_inl]
    have h0 := moving_target_zero F (blockDiagonal J) (eb o.1 (.inl o.2),o.1)
      ((p.1 o.1).col (eb o.1 (.inl o.2))) l j hj d s
    rw [Matrix.neg_apply] at h0
    simp [oneSlot_literal,h0]
  · dsimp only [rawChart,Sum.elim_inr]
    simp [gaugeColumn_literal,gauge_target_zero _ l j hj]

/-- All chart inverses can be computed blockwise once the single
denominator is nonzero. -/
theorem raw_inverse (B : C→Matrix X X K) (h : (blockDiagonal B).det≠0) :
    blockDiagonal B * blockDiagonal (fun j => (B j)⁻¹)=1 := by
  classical
  rw [det_blockDiagonal] at h
  have hn (j) : (B j).det≠0 := Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ _)
  rw [← blockDiagonal_mul]
  simp_rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hn _))]
  exact blockDiagonal_one

theorem raw_cleared_exclusive (es : H↪C) (eb : ∀ j,O j⊕D j≃Axis H L)
    (p : ChartInputs H L C K D) (h : (blockDiagonal p.1).det≠0) :
    Exclusive (clearedMatrix (rawChart es eb p)) := by
  rw [cleared_matrix _ (blockDiagonal (fun j => (p.1 j)⁻¹)) (raw_inverse _ h)]
  intro j l hj d t u
  rw [Matrix.smul_apply,raw_exclusive es eb p _ j l hj d t u,smul_zero]

#print axioms raw_exclusive
#print axioms raw_cleared_exclusive
end
end RectangularH3.Projective
