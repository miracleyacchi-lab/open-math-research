import FourOwnerRounding

namespace RectangularH3.FourOwner
open scoped Nat BigOperators

/-- Two-sided floor differences; periodicity, rather than an assumption on
a wraparound index, gives the genuine cyclic condition. -/
def bit (a h i : ℤ) : ℤ := ((i+1)*h)/a - (i*h)/a

theorem bit_window (a h i : ℤ) (n : ℕ) :
    (∑ j ∈ Finset.range n, bit a h (i+j)) =
      ((i+n)*h)/a - (i*h)/a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,bit]
    push_cast
    rw [← add_assoc i (n:ℤ) 1]
    omega

theorem bit_nonneg {a h : ℤ} (ha : 0<a) (hh : 0≤h) (i : ℤ) :
    0 ≤ bit a h i := by
  have H := Int.ediv_le_ediv ha (show i*h ≤ (i+1)*h by nlinarith)
  unfold bit
  omega

theorem bit_le_one {a h : ℤ} (ha : 0<a) (hh : h≤a) (i : ℤ) :
    bit a h i ≤ 1 := by
  have H := Int.ediv_le_ediv ha (show (i+1)*h≤ i*h+(1:ℤ)*a by nlinarith)
  rw [Int.add_mul_ediv_right _ _ (ne_of_gt ha)] at H
  unfold bit
  omega

theorem bit_period {a : ℤ} (ha : a≠0) (h i : ℤ) :
    bit a h (i+a) = bit a h i := by
  unfold bit
  rw [show (i+a+1)*h = (i+1)*h + h*a by ring,
      show (i+a)*h=i*h+h*a by ring]
  rw [Int.add_mul_ediv_right _ _ ha,Int.add_mul_ediv_right _ _ ha]
  omega

theorem bits_full_period {a : ℕ} (ha : 0<a) (h : ℤ) :
    (∑ j ∈ Finset.range a, bit a h (0+j)) = h := by
  have hza : (a : ℤ)≠0 := by omega
  have hW := bit_window a h 0 a
  simpa [Int.mul_ediv_cancel_left _ hza] using hW

theorem bits_four_least {a h y : ℤ} (ha : 0<a) (hh : y*a≤4*h) (i : ℤ) :
    y ≤ bit a h i + bit a h (i+1) + bit a h (i+2) + bit a h (i+3) := by
  have hQ := Int.ediv_le_ediv ha (show i*h+y*a≤(i+4)*h by nlinarith)
  rw [Int.add_mul_ediv_right _ _ (ne_of_gt ha)] at hQ
  have hS := bit_window a h i 4
  norm_num [Finset.sum_range_succ] at hS
  omega

#print axioms bit_period
#print axioms bits_full_period
#print axioms bits_four_least
end RectangularH3.FourOwner
