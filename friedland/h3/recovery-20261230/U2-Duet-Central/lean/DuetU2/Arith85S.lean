import DuetU2.SmallPos
import Mathlib.Data.Int.Basic

/-!
# 第8.39節の整数計算（P < 2l）

`P = l + v`（`0 < v < l`）、`l = k v + w`、`n = d + 1`、`K = n + s`、`S = s - 1`。区間の長さ
`b_j = ⌊(j+1) l / v⌋ - ⌊j l / v⌋`（`j < S`）、`b_S = d - ⌊S l / v⌋`。
* `bseq_lt`：`b_j = k + [u_j + w ≥ v]`、`u_j = j w mod v`。
* `sum_bseq`：`Σ_{j ≤ S} b_j = d`。
* `B0_eq`：`u_S + l - (b_S + 1) v = K l - P n`（自然数の引き算、論文の `(u + l - (r+1)v)_+ = (Kl - Pn)_+`）。
-/

namespace RectangularH3.DuetU2

open Finset

/-- 区間の長さ。 -/
def bseq (l v d S : ℕ) (j : ℕ) : ℕ := if j < S then (j + 1) * l / v - j * l / v else d - S * l / v

theorem add_div_split {a w v : ℕ} (hv : 0 < v) (hw : w < v) :
    (a + w) / v = a / v + if v ≤ a % v + w then 1 else 0 := by
  have h1 : a + w = (a % v + w) + v * (a / v) := by have := Nat.mod_add_div a v; omega
  rw [h1, Nat.add_mul_div_left _ _ hv]
  have hlt : a % v < v := Nat.mod_lt _ hv
  split_ifs with h
  · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]; ring
  · rw [Nat.div_eq_of_lt (by omega)]; ring

theorem mul_div_l {j k v w : ℕ} (hv : 0 < v) : j * (k * v + w) / v = j * k + j * w / v := by
  rw [show j * (k * v + w) = j * w + v * (j * k) by ring, Nat.add_mul_div_left _ _ hv]; ring

theorem bseq_lt {l v d S j : ℕ} (hv : 0 < v) (hj : j < S) :
    bseq l v d S j = l / v + if v ≤ j * (l % v) % v + l % v then 1 else 0 := by
  have hl : l = l / v * v + l % v := by rw [mul_comm]; exact (Nat.div_add_mod l v).symm
  have hw : l % v < v := Nat.mod_lt _ hv
  have e1 : (j + 1) * l / v = (j + 1) * (l / v) + (j * (l % v) / v +
      if v ≤ j * (l % v) % v + l % v then 1 else 0) := by
    conv_lhs => rw [hl]
    rw [mul_div_l hv, show (j + 1) * (l % v) = j * (l % v) + l % v by ring, add_div_split hv hw]
  have e2 : j * l / v = j * (l / v) + j * (l % v) / v := by
    conv_lhs => rw [hl]
    rw [mul_div_l hv]
  have e3 : (j + 1) * (l / v) = j * (l / v) + l / v := by ring
  unfold bseq
  rw [if_pos hj, e1, e2, e3]
  generalize l / v = q
  generalize (if v ≤ j * (l % v) % v + l % v then 1 else 0) = I
  generalize j * (l % v) / v = r
  omega

theorem u_succ (v w j : ℕ) : (j + 1) * w % v = (j * w % v + w) % v := by
  rw [show (j + 1) * w = j * w + w by ring, Nat.add_mod, Nat.add_mod (j * w % v) w v, Nat.mod_mod]

theorem sum_bseq_lt (l v d S : ℕ) :
    ∀ m, m ≤ S → ∑ j ∈ range m, bseq l v d S j = m * l / v := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [sum_range_succ, ih (by omega)]
    unfold bseq
    rw [if_pos (by omega)]
    have : m * l / v ≤ (m + 1) * l / v := Nat.div_le_div_right (by nlinarith)
    omega

theorem sum_bseq (l v d S : ℕ) (hd : S * l / v ≤ d) :
    ∑ j ∈ range (S + 1), bseq l v d S j = d := by
  rw [sum_range_succ, sum_bseq_lt l v d S S le_rfl]
  unfold bseq
  rw [if_neg (lt_irrefl _)]
  omega

theorem startP_bseq (l v d S : ℕ) (hd : S * l / v ≤ d) :
    startP (bseq l v d S) S + bseq l v d S S = d + S := by
  have := sum_bseq l v d S hd
  rw [sum_range_succ] at this
  unfold startP
  rw [sum_add_distrib]
  simp; omega

/-- **`B₀ = (Kl - Pn)_+`。** -/
theorem B0_eq (l v d S : ℕ) (hd : S * l / v ≤ d) :
    S * (l % v) % v + l - (bseq l v d S S + 1) * v = (d + 1 + S + 1) * l - (l + v) * (d + 1) := by
  unfold bseq
  rw [if_neg (lt_irrefl _)]
  set f := S * l / v with hf
  have hfv : f * v + S * (l % v) % v = S * l := by
    have h1 := Nat.div_add_mod (S * l) v
    have h2 : S * l % v = S * (l % v) % v := by
      rw [Nat.mul_mod S l v, Nat.mul_mod S (l % v) v, Nat.mod_mod]
    rw [hf, ← h2, mul_comm]; exact h1
  have hA : (d - f + 1) * v + f * v = d * v + v := by
    rw [← add_mul, show d - f + 1 + f = d + 1 by omega, add_mul, one_mul]
  have hB : (d + 1 + S + 1) * l = d * l + S * l + 2 * l := by ring
  have hC : (l + v) * (d + 1) = d * l + l + d * v + v := by ring
  omega

/-- `K ≤ ⌈Pn/l⌉` なら `⌊S l / v⌋ ≤ d`。 -/
theorem floor_le_d {l v d K : ℕ} (hl : 0 < l) (hv : 0 < v) (hnK : d + 1 < K)
    (hK : K ≤ ((l + v) * (d + 1) + l - 1) / l) : (K - (d + 1) - 1) * l / v ≤ d := by
  rw [Nat.le_div_iff_mul_le hl] at hK
  suffices h : (K - (d + 1) - 1) * l < (d + 1) * v from
    Nat.lt_add_one_iff.mp ((Nat.div_lt_iff_lt_mul hv).mpr h)
  have hexp : (K - (d + 1) - 1) * l + (d + 1) * l + l = K * l := by
    rw [← add_mul, ← add_one_mul]; congr 1; omega
  have hC : (l + v) * (d + 1) = (d + 1) * l + (d + 1) * v := by ring
  omega

end RectangularH3.DuetU2
