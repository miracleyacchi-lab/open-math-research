import LinkedStencil1920
import OddSecondOverlap1000

namespace RectangularH3.D8Representative
open Gale Nodal

/-- Relabel the 15 *physical* points, not the 57 formal variables.
Every witness is pulled back to the same full raw affine pair space. -/
theorem linked_all_pools_generic2018
    {R A B T : Type*} [Fintype R] [Fintype A] [Fintype B]
    [Fintype T] [DecidableEq A] [DecidableEq B]
    (slot : LinkedIndex1920 → Fin 15) (initial : Fin 15 ↪ R)
    (pool : T → Fin 15 ↪ R)
    (x : R → A → ℂ) (y : R → B → ℂ)
    (h : GaleDirect (initial ∘ slot) (fun t j => (linkedL1920 t j : ℂ)) x y) :
    Contact.Generic (fun z : Vars A B R → ℂ =>
      ∀ i : T, GaleDirect (pool i ∘ slot) (fun t j => (linkedL1920 t j : ℂ))
        (fun p a => z (p,.inl a)) (fun p b => z (p,.inr b))) := by
  classical
  apply Contact.generic_forall
  intro i
  apply generic_gale
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (pool i) initial
    (pool i).injective initial.injective
  have he : π.symm ∘ (initial ∘ slot) = pool i ∘ slot := by
    funext j
    exact π.symm_apply_eq.mpr (hπ (slot j)).symm
  have hh := gale_relabel (Equiv.refl A) (Equiv.refl B) π h
  refine ⟨fun p => x (π p), fun p => y (π p), ?_⟩
  simpa only [he, Equiv.refl_apply] using hh

#print axioms linked_all_pools_generic2018
end RectangularH3.D8Representative
