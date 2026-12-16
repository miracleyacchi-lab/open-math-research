import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

namespace RectangularH3.MatchingCaseThree

variable {k U H V Q X : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup H] [Module k H]
variable [AddCommGroup V] [Module k V] [AddCommGroup Q] [Module k Q]
variable [AddCommGroup X] [Module k X]

/-- Recover the full receiver target, not just its split components:
first solve the exterior, then solve the donor quotient using only
outside relations in the exterior kernel, then solve in the donor image. -/
theorem coupled_receiver_lift
    (A : X →ₗ[k] V) (B : X →ₗ[k] H) (D : U →ₗ[k] H) (π : H →ₗ[k] Q)
    (hA : Function.Surjective A) (hD : π.ker = D.range)
    (hQ : Function.Surjective (π.comp (B.comp A.ker.subtype))) :
    ∀ v h, ∃ x u, A x = v ∧ B x + D u = h := by
  intro v h
  obtain ⟨x₀,hx⟩ := hA v
  obtain ⟨y,hy⟩ := hQ (π (h - B x₀))
  have hy' : π (B (y : X)) = π (h - B x₀) := hy
  have hyA : A (y : X) = 0 := y.property
  have hd : h - B (x₀ + (y : X)) ∈ D.range := by
    rw [← hD]
    change π (h - B (x₀ + ↑y)) = 0
    rw [map_sub, map_add, map_add, hy', map_sub]
    abel
  obtain ⟨u,hu⟩ := hd
  refine ⟨x₀ + y,u,?_,?_⟩
  · rw [map_add,hx,hyA,add_zero]
  · rw [hu]
    abel

/-- Exact image/kernel statement for the outside-diagonal quotient,
given a concrete split receiver chart. -/
theorem exterior_kernel_image
    (A : X →ₗ[k] V) (B : X →ₗ[k] H) (π : H × V →ₗ[k] Q)
    (hπ : π.ker = (B.prod A).range) :
    (π.comp (LinearMap.inl k H V)).ker = (B.comp A.ker.subtype).range := by
  ext h
  change π (h,0) = 0 ↔ ∃ y : A.ker, B (y : X) = h
  have eqv : π (h,0) = 0 ↔ ∃ x, (B x,A x) = (h,0) := by
    change (h,0) ∈ π.ker ↔ _
    rw [hπ]
    rfl
  rw [eqv]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨⟨x,congrArg Prod.snd hx⟩,congrArg Prod.fst hx⟩
  · rintro ⟨y,hy⟩
    exact ⟨y, Prod.ext hy y.property⟩

#print axioms coupled_receiver_lift
#print axioms exterior_kernel_image

end RectangularH3.MatchingCaseThree
