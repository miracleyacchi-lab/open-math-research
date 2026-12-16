import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-! Section 3.1: the exact scalar identity underlying cyclic Hall transport.
It does not prove that any slot allocation lifts to actual tangent rows. -/

namespace RectangularH3

open scoped BigOperators

/-- Use an arbitrary finite successor permutation, so that the arithmetic
does not depend on coercions of cyclic Fin indices. -/
theorem transport_budget {I : Type} [Fintype I] (next : Equiv.Perm I)
    (M : I → ℤ) (b c r : ℤ) (hm : (∑ i : I, M i) = r) :
    (∑ i : I, M i * (M i + M (next i) - b)) -
      (∑ i : I, ((b - M i) * (c - M i - M (next.symm i)) - r + M i + M (next.symm i))) =
        r * ((Fintype.card I : ℤ) + b + c - 2) - (Fintype.card I : ℤ) * b * c := by
  classical
  let Q : ℤ := ∑ i : I, M i ^ 2
  let P : ℤ := ∑ i : I, M i * M (next i)
  have hprev : (∑ i : I, M (next.symm i)) = r :=
    (Equiv.sum_comp next.symm M).trans hm
  have hcross : (∑ i : I, M i * M (next.symm i)) = P := by
    calc
      _ = ∑ i : I, M (next i) * M i := by
        simpa only [Equiv.symm_apply_apply] using
          (Equiv.sum_comp next (fun i => M i * M (next.symm i))).symm
      _ = P := by
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hs : (∑ i : I, M i * (M i + M (next i) - b)) = Q+P-b*r := by
    calc
      _ = ∑ i : I, (M i^2 + M i * M (next i) - b * M i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hm, Q, P]
  have hx : (∑ i : I, ((b-M i)*(c-M i-M (next.symm i))-r+M i+M (next.symm i))) =
      (Fintype.card I : ℤ)*(b*c-r)+(1-c-b)*r+(1-b)*r+Q+P := by
    calc
      _ = ∑ i : I, ((b*c-r)+(1-c-b)*M i+(1-b)*M (next.symm i)+M i^2+M i*M (next.symm i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hm, hprev, hcross,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Q]
  rw [hs,hx]
  ring

#print axioms transport_budget

end RectangularH3
