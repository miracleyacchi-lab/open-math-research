import ElevenNormalizationTransport

namespace RectangularH3.ElevenCore

open scoped BigOperators

def factorTransport (A : Matrix (Fin 9) (Fin 9) ℂ)
    (B : Matrix (Fin 6) (Fin 6) ℂ) :
    (Fin 9 × Fin 6 → ℂ) →ₗ[ℂ] (Fin 9 × Fin 6 → ℂ) where
  toFun v p := ∑ i : Fin 9, ∑ j : Fin 6, A p.1 i * B p.2 j * v (i,j)
  map_add' v w := by
    funext p
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem factorTransport_product
    (A : Matrix (Fin 9) (Fin 9) ℂ)
    (B : Matrix (Fin 6) (Fin 6) ℂ)
    (x : Fin 9 → ℂ) (y : Fin 6 → ℂ) :
    factorTransport A B (scalarProduct x y) =
      scalarProduct (A.mulVec x) (B.mulVec y) := by
  funext p
  change (∑ i : Fin 9, ∑ j : Fin 6, A p.1 i * B p.2 j * (x i * y j)) =
    (∑ i, A p.1 i * x i) * (∑ j, B p.2 j * y j)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem factorTransport_tangent
    (A : Matrix (Fin 9) (Fin 9) ℂ)
    (B : Matrix (Fin 6) (Fin 6) ℂ)
    (x u : Fin 9 → ℂ) (y v : Fin 6 → ℂ) :
    factorTransport A B (scalarProduct u y + scalarProduct x v) =
      scalarProduct (A.mulVec u) (B.mulVec y) +
      scalarProduct (A.mulVec x) (B.mulVec v) := by
  rw [map_add, factorTransport_product, factorTransport_product]

#print axioms factorTransport_tangent
end RectangularH3.ElevenCore
