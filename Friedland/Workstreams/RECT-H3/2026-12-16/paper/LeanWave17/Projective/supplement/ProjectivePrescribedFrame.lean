import ProjectiveGaugeSpan

/-! A prescribed local frame is literally an invertible postcomposition
of the raw chart, so one does not have to identify distinct quotient
vector spaces by a dimension count. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K X O D : Type*} [Field K] [Fintype X] [Fintype O] [Fintype D]
  [DecidableEq X] [DecidableEq O] [DecidableEq D]

theorem Completion.prescribed_frame {A : Matrix X O K} (c : Completion (D:=D) A)
    (F : Matrix D X K) (hF : Function.Surjective F.mulVec) (hFA : F*A=0) :
    ∃ M : Matrix D D K, M.det≠0 ∧ F=M*c.quotient := by
  let M : Matrix D D K := (F*c.forward).submatrix id Sum.inr
  have he : F*c.forward = M*complementSelect := by
    ext d j
    cases j with
    | inl o =>
      rw [c.kills_of_annihilates F hFA]
      simp [Matrix.mul_apply,complementSelect]
    | inr j => simp [Matrix.mul_apply,complementSelect,M]
  have hh := congrArg (fun G : Matrix D (O⊕D) K => G*c.backward) he
  rw [Matrix.mul_assoc F,c.right,Matrix.mul_one,Matrix.mul_assoc M,
    ← Completion.quotient] at hh
  have hs : Function.Surjective M.mulVec := by
    intro y
    obtain ⟨v,hv⟩ := hF y
    exact ⟨c.quotient *ᵥ v,(Matrix.mulVec_mulVec _ _ _).trans
      ((congrArg (fun G : Matrix D X K => G *ᵥ v) hh).symm.trans hv)⟩
  exact ⟨M,isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp hs)),hh⟩

#print axioms Completion.prescribed_frame
end
end RectangularH3.Projective
