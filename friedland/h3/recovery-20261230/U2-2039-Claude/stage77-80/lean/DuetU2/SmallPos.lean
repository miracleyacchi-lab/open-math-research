import DuetU2.SmallB

/-!
# 第8.40節：第二座標の位置と ε の冪（P < 2l）

位置 `startP i + m`（`1 ≤ m ≤ b_i`）を「番号付き」と呼ぶ（`isNum`）。区間の先頭 `startP i` は番号付きでない。
`cntP q` は `q` 以下の番号付きの位置の数で、`startP i + m` では `Σ_{i' < i} b_{i'} + m`（`cntP_start`）。
-/

namespace RectangularH3.DuetU2

open Finset

variable (b : ℕ → ℕ) (S : ℕ)

/-- 番号付きの位置。 -/
def isNum (q : ℕ) : Prop := ∃ i, i ≤ S ∧ startP b i < q ∧ q ≤ startP b i + b i

/-- `q` 以下の番号付きの位置の数。 -/
noncomputable def cntP (q : ℕ) : ℕ :=
  open Classical in ((range (q + 1)).filter (isNum b S)).card

variable {b S}

theorem not_isNum_start (i : ℕ) : ¬ isNum b S (startP b i) := by
  rintro ⟨i', -, h1, h2⟩
  rcases Nat.lt_or_ge i' i with h | h
  · have := startP_mono b (show i' + 1 ≤ i by omega); rw [startP_succ] at this; omega
  · have := startP_mono b h; omega

theorem isNum_mid {i m : ℕ} (hi : i ≤ S) (hm1 : 1 ≤ m) (hm : m ≤ b i) :
    isNum b S (startP b i + m) := ⟨i, hi, by omega, by omega⟩

theorem cntP_zero : cntP b S 0 = 0 := by
  classical
  unfold cntP
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x hx
  have : x = 0 := by simpa using hx
  subst this
  exact not_isNum_start (S := S) 0

theorem cntP_succ (q : ℕ) :
    cntP b S (q + 1) = cntP b S q + (open Classical in if isNum b S (q + 1) then 1 else 0) := by
  classical
  unfold cntP
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

theorem cntP_mono {q q' : ℕ} (h : q ≤ q') : cntP b S q ≤ cntP b S q' := by
  classical
  unfold cntP
  exact card_le_card (filter_subset_filter _ (range_subset_range.mpr (by omega)))

/-- `cntP (startP i + m) = Σ_{i' < i} b_{i'} + m`。 -/
theorem cntP_start : ∀ i, i ≤ S → ∀ m, m ≤ b i →
    cntP b S (startP b i + m) = (∑ i' ∈ range i, b i') + m := by
  intro i
  induction i with
  | zero =>
    intro _ m hm
    induction m with
    | zero => simp [startP, cntP_zero]
    | succ m ih =>
      have hn : isNum b S (startP b 0 + m + 1) := by
        rw [show startP b 0 + m + 1 = startP b 0 + (m + 1) by omega]
        exact isNum_mid (by omega) (by omega) hm
      rw [show startP b 0 + (m + 1) = startP b 0 + m + 1 by omega, cntP_succ, ih (by omega),
        if_pos hn]
      ring
  | succ i ih =>
    intro hi m hm
    induction m with
    | zero =>
      have hn : ¬ isNum b S (startP b i + b i + 1) := by
        rw [← startP_succ]; exact not_isNum_start _
      rw [add_zero, startP_succ, cntP_succ, ih (by omega) (b i) le_rfl, if_neg hn]
      simp [sum_range_succ]
    | succ m ihm =>
      have hn : isNum b S (startP b (i + 1) + m + 1) := by
        rw [show startP b (i + 1) + m + 1 = startP b (i + 1) + (m + 1) by omega]
        exact isNum_mid hi (by omega) hm
      rw [show startP b (i + 1) + (m + 1) = startP b (i + 1) + m + 1 by omega, cntP_succ,
        ihm (by omega), if_pos hn]
      ring

/-- 位置の分解：`q ≤ startP S + b S` はある区間 `i ≤ S` で `startP i ≤ q ≤ startP i + b i`。 -/
theorem exists_interval {q : ℕ} (hq : q ≤ startP b S + b S) :
    ∃ i, i ≤ S ∧ startP b i ≤ q ∧ q ≤ startP b i + b i := by
  by_contra hne
  push Not at hne
  have : ∀ i, i ≤ S → startP b i ≤ q := by
    intro i
    induction i with
    | zero => intro _; simp [startP]
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hne i (by omega) h1
      rw [startP_succ]; omega
  have := hne S le_rfl (this S le_rfl); omega

/-- 番号付きの位置の直前：`q = startP i + m` が番号付きなら、`q - 1` が番号付きなのは `m ≥ 2` のとき。 -/
theorem isNum_pred_iff {i m : ℕ} (hi : i ≤ S) (hm1 : 1 ≤ m) (hm : m ≤ b i) :
    isNum b S (startP b i + m - 1) ↔ 2 ≤ m := by
  constructor
  · intro h
    by_contra hm2
    rw [show startP b i + m - 1 = startP b i by omega] at h
    exact not_isNum_start i h
  · intro hm2
    rw [show startP b i + m - 1 = startP b i + (m - 1) by omega]
    exact isNum_mid hi (by omega) (by omega)

/-- 番号付きの位置は区間の中。 -/
theorem isNum_decomp {q : ℕ} (h : isNum b S q) :
    ∃ i m, i ≤ S ∧ 1 ≤ m ∧ m ≤ b i ∧ q = startP b i + m := by
  obtain ⟨i, hi, h1, h2⟩ := h
  exact ⟨i, q - startP b i, hi, by omega, by omega, by omega⟩

/-- 連続する二つの位置がともに番号付きでないことはない（`b_j ≥ 1`、`j < S`）。 -/
theorem not_two_nonnum (hbpos : ∀ j, j < S → 1 ≤ b j) {q : ℕ} (hq : isNum b S q) (hq3 : 3 ≤ q) :
    isNum b S (q - 1) ∨ isNum b S (q - 2) := by
  obtain ⟨i, m, hi, hm1, hm, rfl⟩ := isNum_decomp hq
  by_cases hm2 : 2 ≤ m
  · left; exact (isNum_pred_iff hi hm1 hm).mpr hm2
  · right
    have hm1' : m = 1 := by omega
    subst hm1'
    -- `q - 2 = startP i - 1` は前の区間の末尾
    have hi1 : 1 ≤ i := by
      by_contra h0
      have : i = 0 := by omega
      subst this; simp [startP] at hq3
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [show startP b (i' + 1) + 1 - 2 = startP b i' + b i' by rw [startP_succ]; omega]
    exact isNum_mid (by omega) (hbpos i' (by omega)) le_rfl

end RectangularH3.DuetU2
