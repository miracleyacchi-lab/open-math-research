import G29KrylovTemporalApply

namespace RectangularH3.Krylov
open Polynomial Finset RectangularH3.Packet.G29Packed
open scoped BigOperators

def digit (B w i : ℕ) : ℕ := w / B^i % B

theorem eval_digit_trace {B m w : ℕ} (hB : 0<B) (hw : w < B^m) :
    (tracePoly (digit B w) m).eval B = w := by
  have hr (m : ℕ) (w : ℕ) (hw : w < B^m) :
      pack B (List.ofFn (fun i : Fin m => digit B w i.val)) = w := by
    induction m generalizing w with
    | zero =>
      have h : w=0 := by simpa [Nat.lt_one_iff] using hw
      simp [h]
    | succ m ih =>
      rw [List.ofFn_succ, pack_cons]
      have hD : w/B < B^m := (Nat.div_lt_iff_lt_mul hB).mpr (by simpa [pow_succ] using hw)
      have he : (fun i : Fin m => digit B w i.succ.val) = fun i => digit B (w/B) i.val := by
        funext i
        simp only [digit, Fin.val_succ, Nat.div_div_eq_div_mul, pow_succ']
      rw [he, ih _ hD]
      simpa only [digit, Fin.val_zero, pow_zero, Nat.div_one] using Nat.mod_add_div w B
  calc
    (tracePoly (digit B w) m).eval B = ∑ i : Fin m, digit B w i.val * B^i.val := by
      simp [tracePoly, eval_finsetSum, eval_monomial, Finset.sum_range]
    _ = pack B (List.ofFn (fun i : Fin m => digit B w i.val)) := (pack_ofFn_power_sum B _).symm
    _ = w := hr m w hw

theorem digit_of_prefix {B w t m : ℕ} (hB : 0<B) (ht : t<m) :
    digit B (w % B^m) t = digit B w t := by
  have hd : B^m = B^t * (B * B^(m-(t+1))) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have he := Nat.mod_add_div w (B^m)
  unfold digit
  conv_rhs => rw [← he]
  rw [show (w % B^m + B^m * (w / B^m)) / B^t =
      (w % B^m) / B^t + B * (B^(m-(t+1))*(w/B^m)) by
    conv_lhs =>
      arg 1
      arg 2
      arg 1
      rw [hd]
    rw [mul_assoc, Nat.add_mul_div_left _ _ (pow_pos hB _)]
    ac_rfl]
  rw [Nat.add_mul_mod_self_left]

theorem digit_of_tail (B w t : ℕ) : digit B (w/B) t = digit B w (t+1) := by
  simp only [digit, Nat.div_div_eq_div_mul, pow_succ']

theorem lane_bound_of_mask {w mask t cap : ℕ}
    (h : w &&& mask = w) (hm : digit (2^32) mask t≤cap) :
    digit (2^32) w t≤cap := by
  simp only [digit, ← pow_mul, ← Nat.shiftRight_eq_div_pow] at hm ⊢
  rw [← h, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
  exact Nat.and_le_right.trans hm

#print axioms eval_digit_trace
#print axioms digit_of_prefix
#print axioms digit_of_tail
#print axioms lane_bound_of_mask
end RectangularH3.Krylov
