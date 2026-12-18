import ElevenVectorIncidenceCalculus

namespace RectangularH3.ElevenCore

open scoped BigOperators

theorem ambient_basis_expansion {m : ℕ} (z : Ambient m) :
    (∑ p : Fin 8 × Fin m, z p • Pi.single p (1 : ℂ)) = z := by
  classical
  funext p
  simp [Pi.single_apply, Finset.sum_ite_eq', mul_comm]

theorem incidence_basis_coordinate {m : ℕ} {V L : Type*}
    [AddCommGroup V] [Module ℂ V]
    (e : Basis L ℂ V) (l : L)
    (F : Ambient m →ₗ[ℂ] V)
    (a : Fin 8 → ℂ) (b : Fin m → ℂ) :
    e.coord l (F (pureCoordinates a b)) =
      ∑ j : Fin 8, ∑ k : Fin m,
        e.coord l (F (Pi.single (j,k) 1)) * a j * b k := by
  classical
  conv_lhs => rw [← ambient_basis_expansion (pureCoordinates a b)]
  rw [map_sum, map_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp [pureCoordinates, map_smul]
  ring

theorem incidence_differential_basis_coordinate {m : ℕ} {V L : Type*}
    [AddCommGroup V] [Module ℂ V]
    (e : Basis L ℂ V) (l : L)
    (F G : Ambient m →ₗ[ℂ] V)
    (a u : Fin 8 → ℂ) (b v : Fin m → ℂ) :
    e.coord l (incidenceDifferential F a b (G,(u,v))) =
      ∑ j : Fin 8, ∑ k : Fin m,
        (e.coord l (G (Pi.single (j,k) 1)) * a j * b k +
          e.coord l (F (Pi.single (j,k) 1)) *
            (u j * b k + a j * v k)) := by
  classical
  simp only [incidenceDifferential, LinearMap.coe_mk, AddHom.coe_mk,
    productDifferential, map_add]
  rw [incidence_basis_coordinate, incidence_basis_coordinate,
    incidence_basis_coordinate]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

#print axioms incidence_differential_basis_coordinate

end RectangularH3.ElevenCore
