import ElevenScalarTensorBasis

namespace RectangularH3.ElevenCore
open scoped BigOperators
open Polynomial

theorem bounded_coeff_eval (n : ℕ) (p : Polynomial ℂ)
    (h : p.natDegree < n) (z : ℂ) :
    (∑ i : Fin n, p.coeff i.val * z ^ i.val) = p.eval z := by
  classical
  rw [Fin.sum_univ_eq_sum_range]
  exact (Polynomial.eval_eq_sum_range' h).symm

noncomputable def polynomialProduct (p q : Polynomial ℂ) :
    Fin 9 × Fin 6 → ℂ :=
  scalarProduct (fun i => p.coeff i.val) (fun j => q.coeff j.val)

theorem polynomialProduct_cross (p q : Polynomial ℂ)
    (hp : p.natDegree < 9) (hq : q.natDegree < 6) (s t : ℂ) :
    crossEvaluation s t (polynomialProduct p q) = p.eval s * q.eval t := by
  rw [polynomialProduct, crossEvaluation_product,
    bounded_coeff_eval 9 p hp, bounded_coeff_eval 6 q hq]

theorem polynomialProduct_kernel (nodes : Fin 13 → ℂ)
    (p q : Polynomial ℂ) (hp : p.natDegree < 9) (hq : q.natDegree < 6)
    (hz : ∀ j, p.eval (nodes j) * q.eval (nodes j) = 0) :
    scalarEvaluation nodes (polynomialProduct p q) = 0 := by
  funext j
  rw [polynomialProduct, scalarEvaluation_product,
    bounded_coeff_eval 9 p hp, bounded_coeff_eval 6 q hq]
  exact hz j

theorem rootFactor_degree_le {J : Type*} (s : Finset J) (z : J → ℂ) :
    (rootFactor s z).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootFactor]
  | @insert j s hj ih =>
    rw [rootFactor, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    calc
      _ ≤ (X - C (z j)).natDegree + (rootFactor s z).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 1 + s.card := by
        rw [Polynomial.natDegree_X_sub_C]
        exact Nat.add_le_add_left ih 1
      _ = _ := Nat.add_comm _ _

end RectangularH3.ElevenCore
