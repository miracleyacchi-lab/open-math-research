import ThirdG7PathDenominator1759
import ThirdG7EffectiveChart1331

namespace RectangularH3.ThirdG9
open MvPolynomial
open scoped BigOperators
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] {m : ℕ}

/-- One diagonal branch in the actual cumulative path ring. The pivot
coefficient itself may depend rationally on preceding centre choices. -/
noncomputable def g7RationalDiagonalFill (d : MvPolynomial (Fin m) K)
    (a : I → Localization.Away d) (i : I) (hi : IsUnit (a i))
    (z : {j // j ≠ i} → Localization.Away d) : I → Localization.Away d :=
  fun j => if h : j = i then (↑hi.unit⁻¹ : Localization.Away d) *
    (-(∑ k, a k.val * z k)) else z ⟨j,h⟩

theorem g7_rational_diagonal_readback (d : MvPolynomial (Fin m) K)
    (t : Fin m → K) (hd : eval t d ≠ 0)
    (a : I → Localization.Away d) (i : I) (hi : IsUnit (a i))
    (z : {j // j ≠ i} → Localization.Away d) :
    (fun j => g7PathEval d t hd (g7RationalDiagonalFill d a i hi z j)) =
      g7OnePivot (fun j => g7PathEval d t hd (a j)) i
        (fun k => g7PathEval d t hd (z k)) := by
  let f := g7PathEval d t hd
  have hp : f (a i) ≠ 0 := isUnit_iff_ne_zero.mp (hi.map f)
  have hx : f (↑hi.unit⁻¹ : Localization.Away d) = (f (a i))⁻¹ := by
    apply (mul_eq_one_iff_eq_inv₀ hp).1
    calc
      _ = f (↑hi.unit⁻¹ : Localization.Away d) * f ↑hi.unit :=
        congrArg (fun z => f (↑hi.unit⁻¹ : Localization.Away d) * f z) hi.unit_spec.symm
      _ = _ := by rw [← map_mul, Units.inv_mul,map_one]
  funext j
  change f (g7RationalDiagonalFill d a i hi z j) = _
  by_cases hj : j = i
  · subst j
    simp only [g7RationalDiagonalFill,g7OnePivot,dite_true,map_mul,hx,map_neg,map_sum]
    rw [div_eq_mul_inv,mul_comm]
  · simp [g7RationalDiagonalFill,g7OnePivot,hj,f]

#print axioms g7_rational_diagonal_readback
end RectangularH3.ThirdG9
