import ElevenCotangentEquations

namespace RectangularH3.ElevenCore

open scoped BigOperators

abbrev Ambient (m : ℕ) := Fin 8 × Fin m → ℂ

def pureCoordinates {m : ℕ} (a : Fin 8 → ℂ) (b : Fin m → ℂ) :
    Ambient m := fun p => a p.1 * b p.2

noncomputable def pullbackCoordinates {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F : Ambient m →ₗ[ℂ] V) (β : V →ₗ[ℂ] ℂ) :
    Fin 8 × Fin m → ℂ :=
  fun p => β (F (Pi.single p 1))

theorem pullback_pairing {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F : Ambient m →ₗ[ℂ] V) (β : V →ₗ[ℂ] ℂ)
    (v : Ambient m) :
    (∑ u : Fin 8, ∑ w : Fin m,
      v (u,w) * pullbackCoordinates F β (u,w)) = β (F v) := by
  classical
  have hv : (∑ p : Fin 8 × Fin m, v p • Pi.single p (1 : ℂ)) = v := by
    ext p
    simp [Pi.single_apply, Finset.sum_ite_eq', mul_comm]
  calc
    _ = ∑ p : Fin 8 × Fin m, v p * pullbackCoordinates F β p := by
      rw [Fintype.sum_prod_type]
    _ = β (F (∑ p : Fin 8 × Fin m, v p • Pi.single p (1 : ℂ))) := by
      simp [pullbackCoordinates, map_sum, map_smul]
    _ = β (F v) := by rw [hv]

theorem quotient_radial_equation {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F : Ambient m →ₗ[ℂ] V) (β : V →ₗ[ℂ] ℂ)
    (a : Fin 8 → ℂ) (b : Fin m → ℂ)
    (h : F (pureCoordinates a b) = 0) :
    (∑ u : Fin 8, ∑ v : Fin m,
      a u * b v * pullbackCoordinates F β (u,v)) = 0 := by
  simpa [pureCoordinates, h] using pullback_pairing F β (pureCoordinates a b)

theorem quotient_first_variation {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F : Ambient m →ₗ[ℂ] V) (β : V →ₗ[ℂ] ℂ)
    (a : Fin 8 → ℂ)
    (h : ∀ b : Fin m → ℂ, β (F (pureCoordinates a b)) = 0)
    (v : Fin m) :
    (∑ u : Fin 8, a u * pullbackCoordinates F β (u,v)) = 0 := by
  classical
  have hp := pullback_pairing F β (pureCoordinates a (Pi.single v 1))
  rw [h] at hp
  simpa [pureCoordinates, Pi.single_apply, Finset.mul_sum, mul_assoc] using hp

theorem quotient_second_variation {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F : Ambient m →ₗ[ℂ] V) (β : V →ₗ[ℂ] ℂ)
    (b : Fin m → ℂ)
    (h : ∀ a : Fin 8 → ℂ, β (F (pureCoordinates a b)) = 0)
    (u : Fin 8) :
    (∑ v : Fin m, b v * pullbackCoordinates F β (u,v)) = 0 := by
  classical
  have hp := pullback_pairing F β (pureCoordinates (Pi.single u 1) b)
  rw [h] at hp
  simpa [pureCoordinates, Pi.single_apply, Finset.sum_ite_eq',
    Finset.sum_ite_eq] using hp

#print axioms pullback_pairing
#print axioms quotient_radial_equation
#print axioms quotient_first_variation
#print axioms quotient_second_variation

end RectangularH3.ElevenCore
