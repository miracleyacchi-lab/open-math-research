import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

namespace RectangularH3.MatchingCaseThree

variable {k X U V W A B : Type*} [Field k]
variable [AddCommGroup X] [Module k X] [AddCommGroup U] [Module k U]
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

/-- Prove a bordered joint chart onto by solving the off-matching RHS,
then the outside residual, then the receiver kernel. The outside solution
does not alter the off-matching equations; its receiver-kernel spill is
removed only at the last step. -/
theorem bordered_surj (lower : X →ₗ[k] A) (main : X →ₗ[k] U)
    (aux : V →ₗ[k] U) (outside : W →ₗ[k] U) (project : U →ₗ[k] B)
    (hl : Function.Surjective lower)
    (ho : Function.Surjective (project.comp outside))
    (hk : project.ker ≤ (main.comp lower.ker.subtype).range ⊔ aux.range) :
    Function.Surjective (fun p : X × V × W =>
      (main p.1 + aux p.2.1 + outside p.2.2, lower p.1)) := by
  rintro ⟨u,a⟩
  obtain ⟨x,hx⟩ := hl a
  obtain ⟨w,hw⟩ := ho (project (u-main x))
  have hw' : project (outside w) = project (u-main x) := hw
  have hmem : u-main x-outside w ∈ project.ker := by
    change project (u-main x-outside w) = 0
    rw [map_sub,hw',sub_self]
  obtain ⟨u₁,h₁,u₂,h₂,hu⟩ := Submodule.mem_sup.mp (hk hmem)
  obtain ⟨z,hz⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  have hzero : lower (z : X)=0 := z.property
  have hz' : main (z : X)=u₁ := hz
  refine ⟨(x+z,v,w),Prod.ext ?_ ?_⟩
  · change main (x+↑z)+aux v+outside w=u
    rw [map_add,hz',hv]
    rw [show main x+u₁+u₂+outside w = main x+(u₁+u₂)+outside w by abel,hu]
    abel
  · change lower (x+↑z)=a
    rw [map_add,hx,hzero,add_zero]

#print axioms bordered_surj
end RectangularH3.MatchingCaseThree
