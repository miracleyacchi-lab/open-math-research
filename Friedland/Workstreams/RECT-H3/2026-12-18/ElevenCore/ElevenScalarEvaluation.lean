import ElevenReserveAllocation

namespace RectangularH3.ElevenCore

open scoped BigOperators

def scalarEvaluation (nodes : Fin 13 → ℂ) :
    (Fin 9 × Fin 6 → ℂ) →ₗ[ℂ] (Fin 13 → ℂ) where
  toFun v j := ∑ p, v p * nodes j ^ (p.1.val + p.2.val)
  map_add' v w := by
    funext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext j
    simp [mul_assoc, Finset.mul_sum]

def scalarMonomialCell (d : Fin 13) : Fin 9 × Fin 6 :=
  (⟨min d.val 8, by omega⟩, ⟨d.val - min d.val 8, by
    have := d.isLt
    omega⟩)

theorem scalarMonomialCell_degree (d : Fin 13) :
    (scalarMonomialCell d).1.val + (scalarMonomialCell d).2.val = d.val := by
  simp [scalarMonomialCell]
  omega

theorem scalarMonomialCell_injective : Function.Injective scalarMonomialCell := by
  intro i j h
  apply Fin.ext
  rw [← scalarMonomialCell_degree i, ← scalarMonomialCell_degree j, h]

theorem scalarEvaluation_monomial (nodes : Fin 13 → ℂ) (d j : Fin 13) :
    scalarEvaluation nodes (Pi.single (scalarMonomialCell d) 1) j =
      nodes j ^ d.val := by
  classical
  simp [scalarEvaluation, Pi.single_apply, Finset.sum_ite_eq',
    scalarMonomialCell_degree]

theorem scalarEvaluation_surjective_of_vandermonde
    (nodes : Fin 13 → ℂ)
    (h : Function.Surjective (fun c : Fin 13 → ℂ =>
      fun j => ∑ d, c d * nodes j ^ d.val)) :
    Function.Surjective (scalarEvaluation nodes) := by
  intro v
  obtain ⟨c,hc⟩ := h v
  refine ⟨∑ d, c d • Pi.single (scalarMonomialCell d) 1, ?_⟩
  funext j
  rw [map_sum]
  simp [Finset.sum_apply, map_smul, scalarEvaluation_monomial]
  exact congrFun hc j

#print axioms scalarEvaluation_surjective_of_vandermonde
end RectangularH3.ElevenCore
