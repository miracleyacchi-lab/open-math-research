import ProjectedLift
import ModularLift
import Target
import Mathlib.Tactic.Ring

/-!
# Interface to the literal rectangular-H3 tangent matrix

The finite certificate can prove surjectivity of the integral tangent at its
modular coordinates by a projected front + residual test. Lifting to complex
coefficients and then to the bounded integer grid needs no ambient finite
elimination. This module does not discharge any H3 format's certificate.
-/

namespace RectangularH3

open Matrix
open scoped BigOperators

abbrev TensorIndex (a b c : Nat) := Fin a × Fin b × Fin c
abbrev ArmIndex (a b c r : Nat) := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))

/-- Columns of the literal derivatives with respect to each factor
coordinate. No tensor-product bases need to be expanded by the checker. -/
def tangentMatrix {R : Type*} [Semiring R] {a b c r : Nat}
    (x : Fin r → Fin a → R) (y : Fin r → Fin b → R) (z : Fin r → Fin c → R) :
    Matrix (TensorIndex a b c) (ArmIndex a b c r) R :=
  fun (i,j,k) (t,s) =>
    match s with
    | .inl h => if h = i then y t j * z t k else 0
    | .inr (.inl h) => if h = j then x t i * z t k else 0
    | .inr (.inr h) => if h = k then x t i * y t j else 0

theorem tangentMatrix_map {R S : Type*} [Semiring R] [Semiring S] {a b c r : Nat}
    (f : R →+* S)
    (x : Fin r → Fin a → R) (y : Fin r → Fin b → R) (z : Fin r → Fin c → R) :
    (tangentMatrix x y z).map f =
      tangentMatrix (fun t i => f (x t i)) (fun t j => f (y t j)) (fun t k => f (z t k)) := by
  ext ⟨i,j,k⟩ ⟨t,s|s|s⟩ <;> simp only [Matrix.map_apply, tangentMatrix] <;>
    split <;> simp

theorem tangentMatrix_action {R : Type*} [CommSemiring R] {a b c r : Nat}
    (x : Fin r → Fin a → R) (y : Fin r → Fin b → R) (z : Fin r → Fin c → R)
    (q : ArmIndex a b c r → R) (i : Fin a) (j : Fin b) (k : Fin c) :
    (tangentMatrix x y z).mulVec q (i,j,k) = ∑ t : Fin r,
      (q (t,.inl i) * (y t j * z t k) + x t i * (q (t,.inr (.inl j)) * z t k) +
        x t i * (y t j * q (t,.inr (.inr k)))) := by
  change (∑ s : ArmIndex a b c r, tangentMatrix x y z (i,j,k) s * q s) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [tangentMatrix, ite_mul, Finset.sum_ite_eq']
  ring

theorem complexSpan_of_tangent_matrix {a b c r : Nat}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (h : Function.Surjective (tangentMatrix x y z).mulVec) :
    ComplexSpan a b c r := by
  refine ⟨x,y,z,?_⟩
  intro T
  obtain ⟨q,hq⟩ := h (fun (i,j,k) => T i j k)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)),
    fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (tangentMatrix_action x y z q i j k)

theorem complexSpan_of_mod_tangent {a b c r p : Nat} [Nontrivial (ZMod p)]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (h : Function.Surjective (tangentMatrix x y z).mulVec) :
    ComplexSpan a b c r := by
  let x₀ : Fin r → Fin a → ℤ := fun t i => ZMod.cast (x t i)
  let y₀ : Fin r → Fin b → ℤ := fun t i => ZMod.cast (y t i)
  let z₀ : Fin r → Fin c → ℤ := fun t i => ZMod.cast (z t i)
  have hm : (tangentMatrix x₀ y₀ z₀).map (Int.castRingHom (ZMod p)) =
      tangentMatrix x y z := by
    have hx : (fun t i => Int.castRingHom (ZMod p) (x₀ t i)) = x := by
      funext t i
      exact ZMod.intCast_zmod_cast (x t i)
    have hy : (fun t i => Int.castRingHom (ZMod p) (y₀ t i)) = y := by
      funext t i
      exact ZMod.intCast_zmod_cast (y t i)
    have hz : (fun t i => Int.castRingHom (ZMod p) (z₀ t i)) = z := by
      funext t i
      exact ZMod.intCast_zmod_cast (z t i)
    rw [tangentMatrix_map, hx, hy, hz]
  have hc : Function.Surjective ((tangentMatrix x₀ y₀ z₀).map (Int.castRingHom ℂ)).mulVec :=
    int_matrix_surjective_of_mod _ (hm ▸ h)
  rw [tangentMatrix_map] at hc
  exact complexSpan_of_tangent_matrix _ _ _ hc

/-- Projected modular certificates feed directly into the existing literal
bounded-grid theorem. Q, P and H are only the certificate spaces. -/
theorem grid_of_mod_projected_tangent {a b c r p : Nat} [Nontrivial (ZMod p)]
    {Q P H : Type*}
    [AddCommGroup Q] [Module (ZMod p) Q] [AddCommGroup P] [Module (ZMod p) P]
    [AddCommGroup H] [Module (ZMod p) H]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (π : (TensorIndex a b c → ZMod p) →ₗ[ZMod p] Q)
    (e : P →ₗ[ZMod p] (TensorIndex a b c → ZMod p))
    (u : H →ₗ[ZMod p] (ArmIndex a b c r → ZMod p)) (D : H →ₗ[ZMod p] P)
    (hp : Function.Surjective (π.comp (tangentMatrix x y z).mulVecLin))
    (he : LinearMap.range e = LinearMap.ker π)
    (hu : (tangentMatrix x y z).mulVecLin.comp u = e.comp D)
    (hD : Function.Surjective D) :
    GridSpan a b c r :=
  grid_of_complex (complexSpan_of_mod_tangent x y z
    (surjective_of_projected_lift _ π e u D hp he hu hD))

#print axioms tangentMatrix_map
#print axioms tangentMatrix_action
#print axioms complexSpan_of_tangent_matrix
#print axioms complexSpan_of_mod_tangent
#print axioms grid_of_mod_projected_tangent

end RectangularH3
