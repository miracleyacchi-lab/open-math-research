import Mathlib.LinearAlgebra.Prod

namespace RectangularH3.MatchingCaseThree

variable {k I J U V W : Type*}
variable [Field k]
variable [AddCommGroup V] [Module k V]
variable [AddCommGroup W] [Module k W]

/-- If the unselected columns already span the projected target, prescribed
selected coordinates can be lifted to the kernel without changing those values. -/
theorem ker_coordinates (A : (I → k) →ₗ[k] V) (P : (I → k) →ₗ[k] W)
    (hP : Function.Surjective P) (hA : Function.Surjective (A.comp P.ker.subtype)) :
    Function.Surjective (P.comp A.ker.subtype) := by
  intro w
  obtain ⟨x, hx⟩ := hP w
  obtain ⟨y, hy⟩ := hA (A x)
  have hyA : A (y : I → k) = A x := hy
  have hyP : P (y : I → k) = 0 := y.property
  refine ⟨⟨x - y, ?_⟩, ?_⟩
  · change A (x - ↑y) = 0
    rw [map_sub, hyA, sub_self]
  · change P (x - ↑y) = w
    rw [map_sub, hx, hyP, sub_zero]

/-- A further independent block evaluation preserves the kernel surjectivity. -/
theorem ker_block_evaluation [AddCommGroup U] [Module k U]
    (A : (I → k) →ₗ[k] V) (P : (I → k) →ₗ[k] W) (B : W →ₗ[k] U)
    (hP : Function.Surjective P) (hA : Function.Surjective (A.comp P.ker.subtype))
    (hB : Function.Surjective B) :
    Function.Surjective (B.comp (P.comp A.ker.subtype)) :=
  hB.comp (ker_coordinates A P hP hA)

/-- If the omitted target is already covered, any dual cokernel form is
determined by its matched-edge component. This holds without dimension counts. -/
theorem dual_cokernel_matched_injective [AddCommGroup U] [Module k U]
    (matchEdge : U →ₗ[k] V) (rest : U →ₗ[k] W)
    (hrest : Function.Surjective rest)
    {f₁ f₂ : V →ₗ[k] k} {g₁ g₂ : W →ₗ[k] k}
    (h₁ : ∀ u, f₁ (matchEdge u) + g₁ (rest u) = 0)
    (h₂ : ∀ u, f₂ (matchEdge u) + g₂ (rest u) = 0)
    (hf : f₁ = f₂) : g₁ = g₂ := by
  subst f₂
  ext w
  obtain ⟨u, rfl⟩ := hrest w
  exact add_left_cancel ((h₁ u).trans (h₂ u).symm)

/-- Multiplying a dual relation by the matched scale after inverse
rescaling on that edge gives exactly the affine family used in the limit. -/
theorem scaled_matched_relation [AddCommGroup U] [Module k U]
    (matchEdge : U →ₗ[k] V) (rest : U →ₗ[k] W)
    (f : V →ₗ[k] k) (g : W →ₗ[k] k) (δ : k) (u : U)
    (h : f (matchEdge u) + g (rest u) = 0) :
    f (δ • matchEdge u) + δ * g (rest u) = 0 := by
  rw [map_smul, smul_eq_mul, ← mul_add, h, mul_zero]

end RectangularH3.MatchingCaseThree

#print axioms RectangularH3.MatchingCaseThree.ker_coordinates
#print axioms RectangularH3.MatchingCaseThree.ker_block_evaluation
#print axioms RectangularH3.MatchingCaseThree.dual_cokernel_matched_injective

#print axioms RectangularH3.MatchingCaseThree.scaled_matched_relation
