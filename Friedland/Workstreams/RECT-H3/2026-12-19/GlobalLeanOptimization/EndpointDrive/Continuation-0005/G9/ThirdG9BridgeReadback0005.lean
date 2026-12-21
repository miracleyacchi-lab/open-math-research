import ThirdG9OriginalSliceEquations0005

namespace RectangularH3.ThirdG9
noncomputable section
open Matrix
open scoped BigOperators

/-- A physical last star contributes one coupled equation, exactly the
sum of the two prescribed source evaluations on this same X/Y crossing.
The ordinary donor directions are not changed in making this readback. -/
theorem g9_physical_shared_bridge0005 {a b c r : ℕ}
    {base : Fin r → Fin c → ℂ} {order : Fin r → ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (extra : Fin r → Fin c → ℂ) (p : G9WeightedPick2342 base order)
    (w : TensorIndex a b c → ℂ) (P Q : Fin c)
    (h : extra p.earlier = Pi.single P 1 + Pi.single Q 1) :
    (∑ u : TensorIndex a b c,
      (g9WeightedFactor2342 x y p u.1 u.2.1 * extra p.earlier u.2.2) * w u) =
    let C (k : Fin c) :=
      if p.reverse then g9SliceEval0005 w k (x p.later) (y p.earlier)
      else g9SliceEval0005 w k (x p.earlier) (y p.later)
    C P + C Q := by
  rw [g9_weighted_cross_slice0005,h]
  simp [Pi.single_apply,add_mul,Finset.sum_add_distrib,ite_mul,Finset.sum_ite_eq']

#print axioms g9_physical_shared_bridge0005
end
end RectangularH3.ThirdG9
