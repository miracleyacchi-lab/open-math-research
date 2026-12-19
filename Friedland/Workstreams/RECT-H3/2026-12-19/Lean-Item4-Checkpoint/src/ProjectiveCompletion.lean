import ProjectiveOutputJet
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Projection

/-! Complete an actual list of independent owner columns, with a known
number of quotient axes, to a genuinely invertible basis chart. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
variable {K X O D : Type*} [Field K] [Fintype X] [Fintype O] [Fintype D]
  [DecidableEq X] [DecidableEq O] [DecidableEq D]

structure Completion (A : Matrix X O K) where
  forward : Matrix X (O⊕D) K
  backward : Matrix (O⊕D) X K
  right : forward*backward=1
  left : backward*forward=1
  owner : ∀ i o, forward i (.inl o) = A i o

/-- Completing owners does not change their coordinates. -/
theorem complete_owners (A : Matrix X O K) (hA : Function.Injective A.mulVec)
    (hc : Fintype.card O + Fintype.card D = Fintype.card X) :
    Nonempty (Completion (D:=D) A) := by
  let F : (O→K) →ₗ[K] X→K := A.mulVecLin
  obtain ⟨C,hC⟩ := Submodule.exists_isCompl F.range
  let pe := Submodule.prodEquivOfIsCompl F.range C hC
  let oe := LinearEquiv.ofInjective F hA
  have hp := pe.finrank_eq
  rw [Module.finrank_prod,Module.finrank_pi,← oe.finrank_eq,Module.finrank_pi] at hp
  let ce : (D→K) ≃ₗ[K] C := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_pi]
    omega)
  let E := (LinearEquiv.sumArrowLequivProdArrow O D K K).trans ((oe.prodCongr ce).trans pe)
  let G := LinearMap.toMatrix' (E : (O⊕D→K) →ₗ[K] X→K)
  let J := LinearMap.toMatrix' (E.symm : (X→K) →ₗ[K] O⊕D→K)
  have hf : G*J=1 := by
    rw [← LinearMap.toMatrix'_comp]
    exact (congrArg LinearMap.toMatrix' E.comp_symm).trans LinearMap.toMatrix'_id
  have hg : J*G=1 := by
    rw [← LinearMap.toMatrix'_comp]
    exact (congrArg LinearMap.toMatrix' E.symm_comp).trans LinearMap.toMatrix'_id
  refine ⟨G,J,hf,hg,?_⟩
  intro i o
  have ho : (LinearEquiv.sumArrowLequivProdArrow O D K K)
      (Pi.single (.inl o) (1:K)) = (Pi.single o 1,0) := by
    ext j <;> simp [Pi.single_apply]
  change LinearMap.toMatrix' E.toLinearMap i (.inl o) = _
  rw [LinearMap.toMatrix'_apply]
  change E (Pi.single (.inl o) 1) i = _
  simp [E,ho,oe,pe,F]
  change (A *ᵥ Pi.single o 1) i = A i o
  rw [mulVec_single_one]
  rfl

/-- Owner rows of the projector are discarded. The complement coordinates
have identity, so its kernel is *exactly* the owner axes. -/
def complementSelect : Matrix D (O⊕D) K := of fun d j =>
  j.elim (fun _ => 0) (fun d' => if d=d' then 1 else 0)

def Completion.quotient {A : Matrix X O K} (c : Completion (D:=D) A) : Matrix D X K :=
  complementSelect*c.backward

theorem Completion.quotient_forward {A : Matrix X O K} (c : Completion (D:=D) A) :
    c.quotient*c.forward = complementSelect := by
  rw [Completion.quotient,Matrix.mul_assoc,c.left,Matrix.mul_one]

omit [DecidableEq O] in
theorem complement_eval (s : O⊕D → K) (d : D) :
    (complementSelect *ᵥ s) d = s (.inr d) := by
  simp [complementSelect,Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type]

theorem Completion.kernel_support {A : Matrix X O K} (c : Completion (D:=D) A)
    (s : O⊕D→K) (h : (c.quotient*c.forward) *ᵥ s=0)
    (j : O⊕D) (hj : j ∉ Set.range (@Sum.inl O D)) : s j=0 := by
  cases j with
  | inl o => exact (hj ⟨o,rfl⟩).elim
  | inr d => simpa [c.quotient_forward,complement_eval] using congrFun h d

#print axioms complete_owners
#print axioms Completion.kernel_support
end
end RectangularH3.Projective
