import ProjectiveCompletion

/-! A prescribed block can serve as the actual quotient. Surjectivity
and killing the owners imply exactly the correct kernel in the chart,
not just an inequality on ranks. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
variable {K X O D : Type*} [Field K] [Fintype X] [Fintype O] [Fintype D]
  [DecidableEq X] [DecidableEq O] [DecidableEq D]

theorem Completion.kills_of_annihilates {A : Matrix X O K} (c : Completion (D:=D) A)
    (F : Matrix D X K) (hFA : F*A=0) (d : D) (o : O) :
    (F*c.forward) d (.inl o) = 0 := by
  change (∑ j,F d j * c.forward j (.inl o)) = 0
  simp only [c.owner,← Matrix.mul_apply,hFA,Matrix.zero_apply]

theorem Completion.prescribed_kernel {A : Matrix X O K} (c : Completion (D:=D) A)
    (F : Matrix D X K) (hF : Function.Surjective F.mulVec) (hFA : F*A=0)
    (s : O⊕D→K) (h : (F*c.forward) *ᵥ s=0) (d : D) :
    s (.inr d)=0 := by
  let M := (F*c.forward).submatrix id Sum.inr
  have he (s : O⊕D→K) : (M *ᵥ fun t => s (.inr t)) = (F*c.forward)*ᵥ s := by
    funext z
    simp [M,Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type,c.kills_of_annihilates F hFA]
  have hs : Function.Surjective M.mulVec := by
    intro y
    obtain ⟨u,hu⟩ := hF y
    refine ⟨_,(he (c.backward *ᵥ u)).trans ?_⟩
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,c.right,Matrix.mul_one,hu]
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr
    (Matrix.mulVec_surjective_iff_isUnit.mp hs)
  have hv : (fun t => s (.inr t))=0 := hi (by rw [he,h,Matrix.mulVec_zero])
  exact congrFun hv d

theorem Completion.quotient_surj {A : Matrix X O K} (c : Completion (D:=D) A) :
    Function.Surjective c.quotient.mulVec := by
  intro y
  refine ⟨c.forward *ᵥ Sum.elim 0 y,?_⟩
  rw [Matrix.mulVec_mulVec,c.quotient_forward]
  funext d
  exact complement_eval _ d

theorem Completion.quotient_annihilates {A : Matrix X O K} (c : Completion (D:=D) A) :
    c.quotient*A=0 := by
  ext d o
  have h := congrFun (congrFun c.quotient_forward d) (.inl o)
  change (∑ i,c.quotient d i * c.forward i (.inl o)) = 0 at h
  simpa [Matrix.mul_apply,c.owner] using h

#print axioms Completion.prescribed_kernel
#print axioms Completion.quotient_surj
#print axioms Completion.quotient_annihilates
end
end RectangularH3.Projective
