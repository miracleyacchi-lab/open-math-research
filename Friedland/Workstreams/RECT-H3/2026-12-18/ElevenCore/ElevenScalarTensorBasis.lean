import ElevenScalarSwapIndependence

namespace RectangularH3.ElevenCore
open scoped BigOperators

def scalarProduct (x : Fin 9 → ℂ) (y : Fin 6 → ℂ) :
    Fin 9 × Fin 6 → ℂ := fun p => x p.1 * y p.2

def crossEvaluation (s t : ℂ) :
    (Fin 9 × Fin 6 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ p, v p * (s ^ p.1.val * t ^ p.2.val)
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [mul_assoc, Finset.mul_sum]

theorem crossEvaluation_product (s t : ℂ)
    (x : Fin 9 → ℂ) (y : Fin 6 → ℂ) :
    crossEvaluation s t (scalarProduct x y) =
      (∑ i, x i * s ^ i.val) * (∑ j, y j * t ^ j.val) := by
  classical
  simp only [crossEvaluation, LinearMap.coe_mk, AddHom.coe_mk, scalarProduct]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem scalarEvaluation_product (nodes : Fin 13 → ℂ)
    (x : Fin 9 → ℂ) (y : Fin 6 → ℂ) (j : Fin 13) :
    scalarEvaluation nodes (scalarProduct x y) j =
      (∑ i, x i * nodes j ^ i.val) *
      (∑ i, y i * nodes j ^ i.val) := by
  rw [← crossEvaluation_product]
  simp [scalarEvaluation, crossEvaluation, pow_add]

theorem scalar_kernel_span_of_41
    (nodes : Fin 13 → ℂ) (hn : Function.Injective nodes)
    (v : Fin 41 → Fin 9 × Fin 6 → ℂ)
    (hv : LinearIndependent ℂ v)
    (hk : ∀ i, scalarEvaluation nodes (v i) = 0) :
    Submodule.span ℂ (Set.range v) = (scalarEvaluation nodes).ker := by
  have hle : Submodule.span ℂ (Set.range v) ≤ (scalarEvaluation nodes).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hk i
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [scalarEvaluation_kernel_dimension nodes hn,
    hv.finrank_span_eq_card]
  simp

#print axioms scalar_kernel_span_of_41
end RectangularH3.ElevenCore
