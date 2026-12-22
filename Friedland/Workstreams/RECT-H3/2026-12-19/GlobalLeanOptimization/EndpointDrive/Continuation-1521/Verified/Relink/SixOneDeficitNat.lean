import Mathlib.Algebra.Order.Floor.Div
namespace RectangularH3.FirstAxes.SixOne
open scoped Nat

theorem actual_deficit_ceil_to_floor (m L c : ℕ) (h : 0<L+c) :
    m - (m*c ⌈/⌉ (L+c)) = (m*L)/(L+c) := by
  let d := L+c
  let q := (m*L)/d
  let r := m*c ⌈/⌉ d
  have hd : 0 < d := h
  have hd₀ : m*d=m*L+m*c := Nat.mul_add _ _ _
  have hqL : q*d ≤ m*L := Nat.div_mul_le_self _ _
  have hqU : m*L < (q+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self q)
  have hqM : q ≤ m := by
    apply (Nat.le_of_mul_le_mul_right _ hd)
    omega
  have hrU : r ≤ m-q := by
    apply (ceilDiv_le_iff_le_mul hd).mpr
    have he : q*d+(m-q)*d=m*d := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hqM]
    rw [mul_comm d (m-q)]
    omega
  have hrL : m-q ≤ r := by
    by_contra! hh
    have hml : q+1+r ≤ m := by omega
    have hl : (q+1)*d+r*d ≤ m*d := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right d hml
    have hc := (ceilDiv_le_iff_le_mul hd).mp (show r≤r from le_rfl)
    rw [mul_comm d r] at hc
    omega
  have he : m = q+r := by omega
  change m-r=q
  exact (Nat.sub_eq_iff_eq_add (hrU.trans (Nat.sub_le _ _))).mpr he

end RectangularH3.FirstAxes.SixOne
