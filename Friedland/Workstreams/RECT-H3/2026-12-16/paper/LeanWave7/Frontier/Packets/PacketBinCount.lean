import PacketBinAddress
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Fin

/-!
# O(1)-description of a packed layout

At each internal cut we may reserve a shared column even when the cut
falls on the boundary. The final bin may reserve all unused columns. This
deliberate overestimate makes the count telescope to exactly k+n−1.
-/
namespace RectangularH3.Packet.Bin
open Finset

variable {m n e k : ℕ}

theorem widths (he : 0<e) (hn : 0<n) (hl : (n-1)*m < k*e) :
    ∃ w : Fin n → ℕ, (∀ j, 0 < w j) ∧ (∑ j, w j = k+(n-1)) ∧
      ∀ (j : Fin n) (q : ℕ), q < k*e → touches m e j.val q →
      q/e-j.val*m/e < w j := by
  let F (i : ℕ) := if i < n then i*m/e+i else k+(n-1)
  let W (i : ℕ) := F (i+1)-F i
  have hp (i : ℕ) (hi : i<n) : F i < F (i+1) := by
    simp only [F,if_pos hi]
    split
    · have hq : i*m/e ≤ (i+1)*m/e :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ i))
      omega
    have hk : i*m/e < k := (Nat.div_lt_iff_lt_mul he).mpr
      ((Nat.mul_le_mul_right m (show i ≤ n-1 by omega)).trans_lt hl)
    omega
  have ht (s : ℕ) (hs : s ≤ n) : ∑ i ∈ range s, W i = F s := by
    induction s with
    | zero => simp [F,hn]
    | succ i ih =>
      rw [sum_range_succ,ih (by omega)]
      exact Nat.add_sub_of_le (hp i hs).le
  refine ⟨fun j => W j.val,fun j => Nat.sub_pos_of_lt (hp _ j.isLt),?_,?_⟩
  · rw [Fin.sum_univ_eq_sum_range W,ht _ le_rfl]
    simp [F]
  intro j q hq hh
  have hs := (Nat.div_lt_iff_lt_mul he).mpr hq
  have hq' : q/e ≤ (j.val+1)*m/e := (Nat.le_div_iff_mul_le he).mpr hh.1.le
  have hq'' : j.val*m/e < q/e+1 := (Nat.div_lt_iff_lt_mul he).mpr hh.2
  simp only [W,F,if_pos j.isLt]
  split <;> omega

theorem trim (hm : 0<m) (he : 0<e) (hk : 0<k) (hn : 0<n) :
    ∃ b, 0 < b ∧ b ≤ n ∧ (b-1)*m < k*e ∧ min (n*m) (k*e) ≤ b*m := by
  let B := (k*e-1)/m+1
  have hb : 0 < B := Nat.succ_pos _
  have hp := Nat.mul_pos hk he
  have hl : (B-1)*m < k*e := by
    have := Nat.div_mul_le_self (k*e-1) m
    unfold B
    rw [Nat.add_sub_cancel]
    omega
  have hu : k*e ≤ B*m := by
    have := Nat.lt_div_mul_add (a:=k*e-1) hm
    unfold B
    rw [Nat.succ_mul]
    omega
  rcases le_total n B with h|h
  · exact ⟨n,hn,le_rfl,(Nat.mul_le_mul_right m (Nat.sub_le_sub_right h 1)).trans_lt hl,
      min_le_left _ _⟩
  exact ⟨B,hb,h,hl,(min_le_right _ _).trans hu⟩

#print axioms widths
#print axioms trim
end RectangularH3.Packet.Bin
