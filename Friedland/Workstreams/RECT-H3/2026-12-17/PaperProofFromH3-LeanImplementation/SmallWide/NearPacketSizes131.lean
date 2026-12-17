import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-! Make the remaining zero-tail packets by even division, as in
NEAR12 §1 equation (2). This yields actual packet sizes, not a bound on
how many could be packed. -/
namespace RectangularH3.SmallWide.Near131
open Finset

def balancedSize (z n : ℕ) (i : Fin n) : ℕ :=
  z/n + if i.val < z%n then 1 else 0

theorem balancedSize_sum {z n : ℕ} (hn : 0 < n) :
    (∑ i : Fin n, balancedSize z n i) = z := by
  have hmod := Nat.mod_lt z hn
  have hd := Nat.mod_add_div z n
  simp only [balancedSize,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Nat.nsmul_eq_mul]
  rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one]
  rw [Fin.card_filter_val_lt, min_eq_right hmod.le]
  omega

theorem balancedSize_le {z n w : ℕ} (hn : 0 < n) (h : z ≤ n*w)
    (i : Fin n) : balancedSize z n i ≤ w := by
  have hd := Nat.mod_add_div z n
  unfold balancedSize
  split
  next hi =>
    by_contra! hb
    have hlarge := Nat.mul_le_mul_left n (show w ≤ z/n by omega)
    omega
  next hi =>
    by_contra! hb
    have hlarge := Nat.mul_lt_mul_of_pos_left (show w < z/n by omega) hn
    omega

/-- NEAR12 (2): if the interval for packet count is nonempty, choose the
maximum count z/(d+1). The first two packets are separate; the theorem
covers the remaining mass z, including z=0. -/
theorem remaining_packet_sizes {z d w : ℕ}
    (hw : 0 < w) (hfit : z ⌈/⌉ w ≤ z/(d+1)) :
    ∃ k : Fin (z/(d+1)) → ℕ,
      (∑ i, k i) = z ∧ ∀ i, d+1 ≤ k i ∧ k i ≤ w ∧ k i ≤ 2*d+1 := by
  let n := z/(d+1)
  have hfit' : z ≤ n*w := by simpa only [Nat.mul_comm] using
    (ceilDiv_le_iff_le_mul hw).mp hfit
  by_cases hzero : z=0
  · subst z
    refine ⟨fun _ => 0, by simp, ?_⟩
    intro i
    have hi := i.isLt
    simp at hi
  have hn : 0 < n := by
    by_contra! hn
    have he : n=0 := by omega
    rw [he,zero_mul] at hfit'
    omega
  have hbudget : n*(d+1) ≤ z := by
    dsimp only [n]
    exact Nat.div_mul_le_self _ _
  have hmin : d+1 ≤ z/n := (Nat.le_div_iff_mul_le hn).2 (by simpa [Nat.mul_comm] using hbudget)
  have hremain : z%(d+1) ≤ d  := Nat.le_of_lt_succ (Nat.mod_lt z (by omega))
  have heq : z%(d+1)+(d+1)*n = z := Nat.mod_add_div z (d+1)
  have hzmax : z ≤ n*(2*d+1) := by
    rw [show 2*d+1 = (d+1)+d by omega,Nat.mul_add,Nat.mul_comm n (d+1)]
    have hd := Nat.mul_le_mul_right d (show 1 ≤ n by omega)
    simp only [one_mul] at hd
    omega
  refine ⟨balancedSize z n,balancedSize_sum hn, fun i => ⟨?_,
    balancedSize_le hn hfit' i,balancedSize_le hn hzmax i⟩⟩
  unfold balancedSize
  omega

#print axioms balancedSize_sum
#print axioms balancedSize_le
#print axioms remaining_packet_sizes
end RectangularH3.SmallWide.Near131
