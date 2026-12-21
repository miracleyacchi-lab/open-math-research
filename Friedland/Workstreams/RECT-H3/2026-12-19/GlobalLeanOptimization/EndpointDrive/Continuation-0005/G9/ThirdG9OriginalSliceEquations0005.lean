import ThirdG9WeightedDual2342

namespace RectangularH3.ThirdG9
noncomputable section
open Matrix
open scoped BigOperators

def g9SliceEval0005 {a b c : ℕ} (w : TensorIndex a b c → ℂ)
    (k : Fin c) (x : Fin a → ℂ) (y : Fin b → ℂ) : ℂ :=
  ∑ i, ∑ j, (x i*y j)*w (i,j,k)

/-- Exact raw evaluation of one physical crossing for its original
routed coefficient vector. A two-source bridge with coefficient
e_P+e_Q gives the sum, not two uncoupled samples. -/
theorem g9_weighted_cross_slice0005 {a b c r : ℕ}
    {base : Fin r → Fin c → ℂ} {order : Fin r → ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (extra : Fin r → Fin c → ℂ) (p : G9WeightedPick2342 base order)
    (w : TensorIndex a b c → ℂ) :
    (∑ u : TensorIndex a b c,
      (g9WeightedFactor2342 x y p u.1 u.2.1 * extra p.earlier u.2.2) * w u) =
    ∑ k, extra p.earlier k * (if p.reverse then
      g9SliceEval0005 w k (x p.later) (y p.earlier) else
      g9SliceEval0005 w k (x p.earlier) (y p.later)) := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : p.reverse = true
  · simp only [g9WeightedFactor2342,h,if_true,g9SliceEval0005,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · have h' : p.reverse = false := Bool.eq_false_of_not_eq_true h
    simp only [g9WeightedFactor2342,h',Bool.false_eq_true,if_false,g9SliceEval0005,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

#print axioms g9_weighted_cross_slice0005
end
end RectangularH3.ThirdG9
