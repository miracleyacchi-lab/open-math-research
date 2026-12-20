import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Ring

namespace RectangularH3.SharedSpine
open Module LinearMap

/-- The actual projected pair tangent is the sum of the two product arms.
The same bilinear quotient map F is used in all evaluations. -/
theorem pairAnnihilator_iff_split {X Y Q : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Q] [Module ℂ Q]
    (F : X →ₗ[ℂ] Y →ₗ[ℂ] Q) (x : X) (y : Y) (φ : Dual ℂ Q) :
    (∀ u v, φ (F u y + F x v) = 0) ↔
      (∀ u, φ (F u y) = 0) ∧ (∀ v, φ (F x v) = 0) := by
  constructor
  · intro h
    exact ⟨fun u => by simpa using h u 0, fun v => by simpa using h 0 v⟩
  · rintro ⟨hu,hv⟩ u v
    simp only [map_add,hu,hv,add_zero]

/-- The FULL_MULTIBATCH §3 scalar extension has exactly the stated
pencil annihilator, not just containment, on each other scalar label.
F0, Fp, phi and the transported local vector are held fixed. -/
theorem scalar_pencil_annihilator_iff {Y Q : Type*}
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Q] [Module ℂ Q]
    (F0 Fp : Y →ₗ[ℂ] Q) (φ : Dual ℂ Q) (y v : Y) (lam mu : ℂ)
    (hmu : mu ≠ lam)
    (hinstall : Fp y = mu • F0 y + (Fp v - mu • F0 v))
    (hcore : φ (Fp v) = lam * φ (F0 v)) :
    φ (Fp y - lam • F0 y) = 0 ↔ φ (F0 y) = φ (F0 v) := by
  have he : φ (Fp y - lam • F0 y) = (mu-lam)*(φ (F0 y)-φ (F0 v)) := by
    rw [hinstall]
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
    rw [hcore]
    ring
  rw [he, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact or_iff_right hmu

#print axioms pairAnnihilator_iff_split
#print axioms scalar_pencil_annihilator_iff
end RectangularH3.SharedSpine
