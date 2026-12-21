import ThirdG9OriginalSliceEquations0005

namespace RectangularH3.ThirdG9
noncomputable section
open Matrix
open scoped BigOperators

/-- True first- and second-arm constraints of a physical owner in one
target slice, before choosing any quotient coordinates. -/
def g9SliceOwnerZero0005 {a b c : ℕ}
    (w : TensorIndex a b c → ℂ) (k : Fin c) (x : Fin a → ℂ) (y : Fin b → ℂ) : Prop :=
  (∀ i, ∑ j, y j * w (i,j,k) = 0) ∧ (∀ j, ∑ i, x i * w (i,j,k) = 0)

/-- Coordinate axis bases allow all physical owner arms and radial
constraints to be read on the same literal zero conormal. -/
theorem g9_axis_owner_ordinary0005 {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (group : Fin r → Fin c)
    (w : TensorIndex a b c → ℂ)
    (h : (tangentMatrix x y (fun t => Pi.single (group t) 1))ᵀ.mulVec w = 0) :
    (∀ t, g9SliceOwnerZero0005 w (group t) (x t) (y t)) ∧
      ∀ t k, g9SliceEval0005 w k (x t) (y t) = 0 := by
  classical
  constructor
  · intro t
    constructor
    · intro i
      have hh := congrFun h (t,Sum.inl i)
      simp only [Matrix.mulVec,Matrix.transpose_apply,dotProduct] at hh
      change (∑ u : TensorIndex a b c,
        (if i=u.1 then y t u.2.1 * Pi.single (group t) 1 u.2.2 else 0)*w u) = 0 at hh
      rw [Fintype.sum_prod_type] at hh
      simp only [Fintype.sum_prod_type,ite_mul,zero_mul] at hh
      simp [Pi.single_apply,Finset.sum_ite_eq,Finset.sum_ite_eq'] at hh
      exact hh
    · intro j
      have hh := congrFun h (t,Sum.inr (Sum.inl j))
      simp only [Matrix.mulVec,Matrix.transpose_apply,dotProduct] at hh
      change (∑ u : TensorIndex a b c,
        (if j=u.2.1 then x t u.1 * Pi.single (group t) 1 u.2.2 else 0)*w u) = 0 at hh
      rw [Fintype.sum_prod_type] at hh
      simp only [Fintype.sum_prod_type,ite_mul,zero_mul] at hh
      simp [Pi.single_apply,Finset.sum_ite_eq,Finset.sum_ite_eq'] at hh
      exact hh
  · intro t k
    have hh := congrFun h (t,Sum.inr (Sum.inr k))
    simp only [Matrix.mulVec,Matrix.transpose_apply,dotProduct] at hh
    change (∑ u : TensorIndex a b c,
      (if k=u.2.2 then x t u.1 * y t u.2.1 else 0)*w u) = 0 at hh
    rw [Fintype.sum_prod_type] at hh
    simpa [g9SliceEval0005,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq'] using hh

#print axioms g9_axis_owner_ordinary0005
end
end RectangularH3.ThirdG9
