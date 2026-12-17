import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin

/-! Exact integer count for the nonintegral Fourier batch. No real
division, ceiling approximation, or axiom concerning generic rank. -/
namespace RectangularH3.Fourier130

def addedCount (b e s : ℕ) : ℕ := b * (e-s) / e

theorem physical_count {a b e q s r : ℕ}
    (he : 0 < e) (hse : s ≤ e) (hqa : q + 1 ≤ a)
    (hr : r ≤ a*b) (hbudget : (q*e+s)*b ≤ e*(a*b-r)) :
    r ≤ (a-q-1)*b + addedCount b e s := by
  let m := (a-q-1)*b
  have hsplitA : q + 1 + (a-q-1) = a := by omega
  have hsplitE : s + (e-s) = e := by omega
  have hbalance : (q*e+s)*b + m*e + b*(e-s) = a*b*e := by
    calc
      (q*e+s)*b + m*e + b*(e-s) =
          (q + 1 + (a-q-1))*b*e + (s + (e-s))*b - e*b := by
          have hdistrib : (q*e+s)*b + m*e + b*(e-s) + e*b =
              (q + 1 + (a-q-1))*b*e + (s + (e-s))*b := by dsimp [m]; ring
          omega
      _ = a*b*e := by rw [hsplitA,hsplitE]; omega
  have hbudget' : (q*e+s)*b + r*e ≤ a*b*e := by
    have hd : (a*b-r+r)*e = a*b*e := by rw [Nat.sub_add_cancel hr]
    rw [Nat.add_mul] at hd
    have hb := hbudget
    rw [Nat.mul_comm e] at hb
    omega
  have hineq : (r-m)*e ≤ b*(e-s) := by
    by_cases hm : m ≤ r
    · have hmul : (r-m)*e + m*e = r*e := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hm]
      omega
    · have hm' : r-m = 0 := by omega
      simp [hm']
  have hdiv := (Nat.le_div_iff_mul_le he).2 hineq
  unfold addedCount
  omega

theorem count_index {b k : ℕ} {D : Type*} [Fintype D] :
    Fintype.card ((Fin b × Fin k) ⊕ D) = k * b + Fintype.card D := by
  simp [Nat.mul_comm]

#print axioms physical_count
#print axioms count_index
end RectangularH3.Fourier130
