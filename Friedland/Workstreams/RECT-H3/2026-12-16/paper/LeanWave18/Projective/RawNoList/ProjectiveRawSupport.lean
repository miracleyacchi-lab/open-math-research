import ProjectiveRawTests
/-! Identify the precise owner kernel and receiving block in raw coordinates. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K H L C J X : Type*} [Field K]
  [Fintype H] [Fintype L] [Fintype C] [Fintype J] [Fintype X]
  [DecidableEq H] [DecidableEq L] [DecidableEq J] [DecidableEq C] [DecidableEq X]
  {O D : C → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [∀ j,Fintype (O j)]

theorem raw_owner (eb : ∀ j, O j ⊕ D j ≃ X)
    (B : C→Matrix X X K) (j : C) (o : O j) (z : X × C) :
    blockDiagonal B z (ownerSel eb ⟨j,o⟩) =
      if z.2=j then (B j).col (eb j (.inl o)) z.1 else 0 := by
  change blockDiagonal B z (eb j (.inl o),j) = _
  rcases z with ⟨z,i⟩
  by_cases hi : i=j
  · subst i
    simp
  · simp [blockDiagonal_apply,hi]

theorem raw_selector_support (eb : ∀ j, O j ⊕ D j ≃ Axis H L)
    (B : ∀ j, Matrix (D j) (D j) K) (hB : ∀ j, (B j).det ≠ 0)
    (s : Rim H L C → K) (hs : chartSelector eb B *ᵥ s=0) :
    ∀ i, i ∉ Set.range (ownerSel eb) → s i=0 := by
  intro i hi
  rcases i with ⟨a,j⟩
  obtain ⟨t, rfl⟩ := (eb j).surjective a
  cases t with
  | inl o => exact (hi ⟨⟨j,o⟩,rfl⟩).elim
  | inr d =>
    have hiB := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hB j)))
    let P : Matrix (D j) (Axis H L) K :=
      of fun k x => if x=eb j (.inr k) then 1 else 0
    have hh : P *ᵥ (fun x => s (x,j))=0 := by
      apply hiB
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_zero]
      funext r
      have he := congrFun hs (⟨j,r⟩ : Outputs D)
      simp [Matrix.mulVec_apply_eq_sum,chartSelector,Fintype.sum_prod_type] at he
      simpa [P,Matrix.mulVec_apply_eq_sum] using he
    simpa [P,Matrix.mulVec_apply_eq_sum] using congrFun hh d

theorem raw_kernel (eb : ∀ j, O j ⊕ D j ≃ Axis H L)
    (p : ChartInputs H L C K D) (J : Matrix (Rim H L C) (Rim H L C) K)
    (hJ : blockDiagonal p.1 * J=1) (hB : ∀ j, (p.2.2 j).det ≠ 0)
    (s : Rim H L C → K) (hs : (chartSelector eb p.2.2 * J * blockDiagonal p.1) *ᵥ s=0) :
    ∀ i, i ∉ Set.range (ownerSel eb) → s i=0 := by
  rw [Matrix.mul_assoc, mul_eq_one_comm.mp hJ, Matrix.mul_one] at hs
  exact raw_selector_support eb _ hB s hs

theorem raw_recv_none {D : Option J → Type*}
    (F : ∀ j,Matrix (D j) X K) :
    recv (blockQuotient F) none = slice (J:=J) (F none) := by
  ext d ⟨a,j⟩
  cases j <;> simp [recv,quotient_entry,slice]

#print axioms raw_owner
#print axioms raw_kernel
#print axioms raw_recv_none
end
end RectangularH3.Projective
