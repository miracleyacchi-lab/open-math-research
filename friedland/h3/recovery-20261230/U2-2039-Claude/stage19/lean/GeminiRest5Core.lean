/-
  Stage 18 (Gemini): Independent Lean 4.33.1 Core for `RestObligation5`
  (`a = 8, b ≥ 90`; `9 ≤ a ≤ 11, b ≥ 70`; `12 ≤ a, 70 ≤ b ≤ 99`).

  This file is 100% self-contained (zero Mathlib imports, pure Lean 4.33.1 `Init`)
  and is strictly compiled and independently verified with `leanchecker -v`.

  Main Theorems:
    1. `corr715_a8_ge90`: For ALL `a = 8, 90 ≤ b` (no upper bound on `b`!),
       `L + 2 = 8 + b`, `E = L + d`, `r + E = 8 * b`, `4 * d < L`, `E < d^2`,
       proves `Corr715 8 b E r d L` (ZERO `Thm74Bridge` needed; pairs with
       `¬middleZ` + `CentralMinV24` inside `after1329 S`).
    2. `corr715_a9_11_ge70`: For ALL `9 ≤ a ≤ 11, 70 ≤ b` (no upper bound on `b`!),
       `L + 2 = a + b`, `E = L + d`, `r + E = a * b`, `3 * d < L`, `E < d^2`,
       proves `Corr715 a b E r d L` (ZERO `Thm74Bridge` AND ZERO `CentralMinV24` needed!).
    3. `small_b_a12_70_99`: For ALL `12 ≤ a ≤ b, 70 ≤ b ≤ 99`,
       `L + 2 = a + b`, `E = L + d`, `r + E = a * b`, `3 * d < L`, `E < d^2`,
       `Bounds986 a b d L`, proves `Corr715 a b E r d L ∨ (2 ≤ d ∧ d ≤ b - 2 ∧ Cond28 b E r d (K74 a b E d))`
       (closing ALL `12 ≤ a, 70 ≤ b ≤ 99` with ZERO exceptions!).

  Together with Stages 15–17, this reduces `RestObligation2` to `RestObligation6`:
    `(5 ≤ a ≤ 7 ∧ b ≤ 500) ∨ (a = 8 ∧ b ≤ 89) ∨ (9 ≤ a ≤ 11 ∧ b ≤ 69) ∨ (12 ≤ a ∧ b ≤ 69)`.
-/

namespace RectangularH3.GeminiU2.Rest5Core

/-- Ceiling division `(x + y - 1) / y`. -/
def ceilDiv (x y : Nat) : Nat := (x + y - 1) / y

/-- Mirror of `ThirdV.K715`. -/
def K715 (E r d L : Nat) : Nat :=
  max (ceilDiv (E * E) (d * L)) (ceilDiv (E * r) (d * (r - E)))

/-- Mirror of `ThirdV.Corr715`. -/
def Corr715 (a b E r d L : Nat) : Prop :=
  let k := K715 E r d L
  let t := ceilDiv k (a - 2)
  let D := d + (a - 2)
  d ≤ L ∧ 2 * E ≤ r ∧ t * D ≤ b - k ∧ D + t * d ≤ b - k

/-- Mirror of `Reduction980.bounds986`. -/
def Bounds986 (a b d L : Nat) : Prop :=
  ∀ j : Nat, 5 ≤ j → j + 8 ≤ a → 3 * j * j + 5 * j ≤ 2 * b → (j - 2) * d < L

/-- V24 Theorem 7.4 parameter `k = ⌈E / min(d + a - 3, b - 1)⌉`. -/
def K74 (a b E d : Nat) : Nat :=
  ceilDiv E (min (d + a - 3) (b - 1))

/-- V24 Corollary 7.5 sufficient condition (28). -/
def Cond28 (b E r d k : Nat) : Prop :=
  0 < k ∧ k * d < E ∧
  k * E * E ≤ b * d * (E - k * d) ∧
  k * E * E ≤ r * (E - k * d) ∧
  E * E ≤ r * d

/-! ### Basic helpers -/

theorem ceilDiv_le_iff_le_mul {x y m : Nat} (hy : 0 < y) (hx : x ≤ m * y) :
    ceilDiv x y ≤ m := by
  unfold ceilDiv
  have h1 : x + y - 1 < (m + 1) * y := by
    have : (m + 1) * y = m * y + y := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : (x + y - 1) / y < m + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
  omega

theorem ceilDiv_pos {x y : Nat} (hx : 0 < x) (hy : 0 < y) : 0 < ceilDiv x y := by
  unfold ceilDiv
  have h1 : y ≤ x + y - 1 := by omega
  have h2 : 1 ≤ (x + y - 1) / y := (Nat.le_div_iff_mul_le hy).mpr (by simpa using h1)
  omega

theorem ceilDiv_mul_lt {x y : Nat} (hy : 0 < y) : ceilDiv x y * y < x + y := by
  unfold ceilDiv
  have h := Nat.div_mul_le_self (x + y - 1) y
  omega

theorem quad_concave_nonneg {A B C d d1 d2 : Int}
    (hA : 0 ≤ A) (h1 : d1 ≤ d) (h2 : d ≤ d2)
    (hQ1 : 0 ≤ B * d1 - A * d1 * d1 - C)
    (hQ2 : 0 ≤ B * d2 - A * d2 * d2 - C) :
    0 ≤ B * d - A * d * d - C := by
  by_cases heq : d1 = d2
  · have : d = d1 := by omega
    rw [this]; exact hQ1
  · have hpos : 0 < d2 - d1 := by omega
    have hw1 : 0 ≤ d2 - d := by omega
    have hw2 : 0 ≤ d - d1 := by omega
    have ht1 : 0 ≤ (d2 - d) * (B * d1 - A * d1 * d1 - C) := Int.mul_nonneg hw1 hQ1
    have ht2 : 0 ≤ (d - d1) * (B * d2 - A * d2 * d2 - C) := Int.mul_nonneg hw2 hQ2
    have ht3 : 0 ≤ A * (d2 - d1) * (d - d1) * (d2 - d) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hA (by omega)) hw2) hw1
    have hid : (d2 - d1) * (B * d - A * d * d - C) =
        (d2 - d) * (B * d1 - A * d1 * d1 - C) +
        (d - d1) * (B * d2 - A * d2 * d2 - C) +
        A * (d2 - d1) * (d - d1) * (d2 - d) := by grind
    have hmul : 0 ≤ (d2 - d1) * (B * d - A * d * d - C) := by omega
    by_cases hneg : B * d - A * d * d - C < 0
    · have : (d2 - d1) * (B * d - A * d * d - C) < 0 :=
        Int.mul_neg_of_pos_of_neg hpos hneg
      omega
    · omega

theorem ab_lower_441_exact {a b L : Int} (hab : a ≤ b) (h516 : 5 * b ≤ 16 * a)
    (hl : L + 2 = a + b) :
    80 * (L + 2) * (L + 2) ≤ 441 * a * b := by
  have h1 : 0 ≤ (16 * a - 5 * b) * (16 * b - 5 * a) :=
    Int.mul_nonneg (by omega) (by omega)
  have h2 : 441 * a * b - 80 * (L + 2) * (L + 2) = (16 * a - 5 * b) * (16 * b - 5 * a) := by
    grind
  omega

/-- Shared upper bound `3 * (K715 * d) < 4 * L + 7 * d` whenever `3 * d < L` and `4 * E ≤ r`. -/
theorem k715_bound_3 {E r d L : Nat} (hd : 0 < d) (hL : 0 < L)
    (heq : E = L + d) (h3d : 3 * d < L) (h4E : 4 * E ≤ r) :
    3 * (K715 E r d L * d) < 4 * L + 7 * d := by
  have hrE : 0 < r - E := by omega
  have hdL : 0 < d * L := Nat.mul_pos hd hL
  have hdrE : 0 < d * (r - E) := Nat.mul_pos hd hrE
  let k1 := ceilDiv (E * E) (d * L)
  let k2 := ceilDiv (E * r) (d * (r - E))
  have hk1 : 3 * (k1 * d) < 4 * L + 7 * d := by
    have b1 : k1 * (d * L) < E * E + d * L := ceilDiv_mul_lt hdL
    by_cases h : 4 * L + 7 * d ≤ 3 * (k1 * d)
    · have hmul : (4 * L + 7 * d) * L ≤ 3 * (k1 * d) * L := Nat.mul_le_mul_right L h
      have h3 : 3 * (k1 * d) * L = 3 * (k1 * (d * L)) := by
        rw [Nat.mul_assoc 3, Nat.mul_assoc k1]
      have h3dL : 3 * (d * d) < d * L := by
        have hlt : 3 * d * d < L * d := Nat.mul_lt_mul_of_pos_right h3d hd
        have h1 : 3 * (d * d) = 3 * d * d := (Nat.mul_assoc 3 d d).symm
        have h2 : d * L = L * d := Nat.mul_comm d L
        omega
      have h3dLL : 3 * (d * L) < L * L := by
        have hlt : 3 * d * L < L * L := Nat.mul_lt_mul_of_pos_right h3d hL
        have h1 : 3 * (d * L) = 3 * d * L := (Nat.mul_assoc 3 d L).symm
        omega
      have hEsq : E * E = L * L + 2 * (d * L) + d * d := by rw [heq]; grind
      have hRHS : (4 * L + 7 * d) * L = 4 * (L * L) + 7 * (d * L) := by grind
      omega
    · omega
  have hk2 : 3 * (k2 * d) < 4 * L + 7 * d := by
    have b2 : k2 * (d * (r - E)) < E * r + d * (r - E) := ceilDiv_mul_lt hdrE
    by_cases h : 4 * L + 7 * d ≤ 3 * (k2 * d)
    · have hmul : (4 * L + 7 * d) * (r - E) ≤ 3 * (k2 * d) * (r - E) :=
        Nat.mul_le_mul_right (r - E) h
      have h3 : 3 * (k2 * d) * (r - E) = 3 * (k2 * (d * (r - E))) := by
        rw [Nat.mul_assoc 3, Nat.mul_assoc k2]
      have h3r : 3 * r ≤ 4 * (r - E) := by omega
      have hEr : 3 * (E * r) ≤ 4 * E * (r - E) := by
        have h1 : 3 * (E * r) = E * (3 * r) := by grind
        have h2 : 4 * E * (r - E) = E * (4 * (r - E)) := by grind
        rw [h1, h2]; exact Nat.mul_le_mul_left E h3r
      have hRHS : (4 * L + 7 * d) * (r - E) = 4 * E * (r - E) + 3 * (d * (r - E)) := by
        rw [heq]; grind
      omega
    · omega
  change 3 * (max k1 k2 * d) < 4 * L + 7 * d
  by_cases h : k1 ≤ k2
  · rw [Nat.max_eq_right h]; exact hk2
  · rw [Nat.max_eq_left (by omega)]; exact hk1

/-! ### 1. `a = 8, 90 ≤ b` → `Corr715` (Zero `Thm74Bridge`!) -/

/-- For ALL `a = 8, 90 ≤ b` (no upper bound on `b`), `4 * d < L`, `E < d^2`,
    proves `Corr715 8 b E r d L`. -/
theorem corr715_a8_ge90 {b E r d L : Nat}
    (hb : 90 ≤ b) (hl : L + 2 = 8 + b) (heq : E = L + d) (hvol : r + E = 8 * b)
    (h4d : 4 * d < L) (hsq : E < d * d) :
    Corr715 8 b E r d L := by
  have hd11 : 11 ≤ d := by
    by_cases h9 : d ≤ 9
    · have : d * d ≤ 9 * 9 := Nat.mul_le_mul h9 h9; omega
    · by_cases h10 : d = 10
      · subst h10; omega
      · omega
  have h5E : 5 * E ≤ r := by omega
  have hrE : 0 < r - E := by omega
  have hdL : 0 < d * L := Nat.mul_pos (by omega) (by omega)
  have hdrE : 0 < d * (r - E) := Nat.mul_pos (by omega) hrE
  dsimp only [Corr715]
  let k1 := ceilDiv (E * E) (d * L)
  let k2 := ceilDiv (E * r) (d * (r - E))
  let k := K715 E r d L
  let t := ceilDiv k 6
  have hk1 : 4 * (k1 * d) < 5 * L + 9 * d := by
    have b1 : k1 * (d * L) < E * E + d * L := ceilDiv_mul_lt hdL
    by_cases h : 5 * L + 9 * d ≤ 4 * (k1 * d)
    · have hmul : (5 * L + 9 * d) * L ≤ 4 * (k1 * d) * L := Nat.mul_le_mul_right L h
      have h4 : 4 * (k1 * d) * L = 4 * (k1 * (d * L)) := by
        rw [Nat.mul_assoc 4, Nat.mul_assoc k1]
      have h4dL : 4 * (d * d) < d * L := by
        have hlt : 4 * d * d < L * d := Nat.mul_lt_mul_of_pos_right h4d (by omega)
        have h1 : 4 * (d * d) = 4 * d * d := (Nat.mul_assoc 4 d d).symm
        have h2 : d * L = L * d := Nat.mul_comm d L
        omega
      have h4dLL : 4 * (d * L) < L * L := by
        have hlt : 4 * d * L < L * L := Nat.mul_lt_mul_of_pos_right h4d (by omega)
        have h1 : 4 * (d * L) = 4 * d * L := (Nat.mul_assoc 4 d L).symm
        omega
      have hEsq : E * E = L * L + 2 * (d * L) + d * d := by rw [heq]; grind
      have hRHS : (5 * L + 9 * d) * L = 5 * (L * L) + 9 * (d * L) := by grind
      omega
    · omega
  have hk2 : 4 * (k2 * d) < 5 * L + 9 * d := by
    have b2 : k2 * (d * (r - E)) < E * r + d * (r - E) := ceilDiv_mul_lt hdrE
    by_cases h : 5 * L + 9 * d ≤ 4 * (k2 * d)
    · have hmul : (5 * L + 9 * d) * (r - E) ≤ 4 * (k2 * d) * (r - E) :=
        Nat.mul_le_mul_right (r - E) h
      have h4 : 4 * (k2 * d) * (r - E) = 4 * (k2 * (d * (r - E))) := by
        rw [Nat.mul_assoc 4, Nat.mul_assoc k2]
      have h4r : 4 * r ≤ 5 * (r - E) := by omega
      have hEr : 4 * (E * r) ≤ 5 * E * (r - E) := by
        have h1 : 4 * (E * r) = E * (4 * r) := by grind
        have h2 : 5 * E * (r - E) = E * (5 * (r - E)) := by grind
        rw [h1, h2]; exact Nat.mul_le_mul_left E h4r
      have hRHS : (5 * L + 9 * d) * (r - E) = 5 * E * (r - E) + 4 * (d * (r - E)) := by
        rw [heq]; grind
      omega
    · omega
  have hk_lt : 4 * (k * d) < 5 * L + 9 * d := by
    have hkeq : k = max k1 k2 := rfl
    rw [hkeq]
    by_cases h : k1 ≤ k2
    · rw [Nat.max_eq_right h]; exact hk2
    · rw [Nat.max_eq_left (by omega)]; exact hk1
  have ht_lt : t * 6 < k + 6 := ceilDiv_mul_lt (by omega : 0 < 6)
  have htd_lt : 24 * (t * d) < 5 * L + 33 * d := by
    have hmul : t * 6 * d < (k + 6) * d := Nat.mul_lt_mul_of_pos_right ht_lt (by omega)
    have h1 : 24 * (t * d) = 4 * (t * 6 * d) := by grind
    have h2 : 4 * ((k + 6) * d) = 4 * (k * d) + 24 * d := by grind
    omega
  have hmul_k : ∀ c : Nat, c ≤ d → (4 * c) * k ≤ 4 * (k * d) := by
    intro c hc
    have h1 : k * c ≤ k * d := Nat.mul_le_mul_left k hc
    have h2 : (4 * c) * k = 4 * (k * c) := by grind
    omega
  change d ≤ L ∧ 2 * E ≤ r ∧ t * (d + 6) ≤ b - k ∧ d + 6 + t * d ≤ b - k
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have hdist : t * (d + 6) = t * d + t * 6 := Nat.mul_add t d 6
    by_cases hk6 : k ≤ 6
    · have ht1 : t ≤ 1 := ceilDiv_le_iff_le_mul (by omega : 0 < 6) (by omega)
      have : t * (d + 6) ≤ d + 6 := by
        have := Nat.mul_le_mul_right (d + 6) ht1; simpa using this
      omega
    · have h28d : 28 * d ≤ 4 * (k * d) := by
        have h1 : 7 * d ≤ k * d := Nat.mul_le_mul_right d (by omega); omega
      by_cases hd14 : d ≤ 14
      · have hE196 : E < 196 := by
          have : d * d ≤ 14 * 14 := Nat.mul_le_mul hd14 hd14; omega
        have h44k : 44 * k < 5 * L + 9 * d := by have := hmul_k 11 hd11; omega
        by_cases hk12 : k ≤ 12
        · have ht2 : t ≤ 2 := ceilDiv_le_iff_le_mul (by omega : 0 < 6) (by omega)
          have : t * (d + 6) ≤ 2 * (d + 6) := Nat.mul_le_mul_right (d + 6) ht2
          omega
        · omega
      · have h60k : 60 * k < 5 * L + 9 * d := by have := hmul_k 15 (by omega); omega
        omega
  · by_cases hk6 : k ≤ 6
    · have ht1 : t ≤ 1 := ceilDiv_le_iff_le_mul (by omega : 0 < 6) (by omega)
      have : t * d ≤ d := by
        have := Nat.mul_le_mul_right d ht1; simpa using this
      omega
    · have h28d : 28 * d ≤ 4 * (k * d) := by
        have h1 : 7 * d ≤ k * d := Nat.mul_le_mul_right d (by omega); omega
      by_cases hd14 : d ≤ 14
      · have hE196 : E < 196 := by
          have : d * d ≤ 14 * 14 := Nat.mul_le_mul hd14 hd14; omega
        have h44k : 44 * k < 5 * L + 9 * d := by have := hmul_k 11 hd11; omega
        by_cases hk12 : k ≤ 12
        · have ht2 : t ≤ 2 := ceilDiv_le_iff_le_mul (by omega : 0 < 6) (by omega)
          have : t * d ≤ 2 * d := Nat.mul_le_mul_right d ht2
          omega
        · omega
      · have h60k : 60 * k < 5 * L + 9 * d := by have := hmul_k 15 (by omega); omega
        by_cases hk12 : k ≤ 12
        · have ht2 : t ≤ 2 := ceilDiv_le_iff_le_mul (by omega : 0 < 6) (by omega)
          have : t * d ≤ 2 * d := Nat.mul_le_mul_right d ht2
          omega
        · have h52d : 52 * d ≤ 4 * (k * d) := by
            have h1 : 13 * d ≤ k * d := Nat.mul_le_mul_right d (by omega); omega
          omega

/-! ### 2. `9 ≤ a ≤ 11, 70 ≤ b` → `Corr715` (Zero `Thm74Bridge`, Zero `CentralMinV24`!) -/

/-- For ALL `9 ≤ a ≤ 11, 70 ≤ b` (no upper bound on `b`), `3 * d < L`, `E < d^2`,
    proves `Corr715 a b E r d L`. -/
theorem corr715_a9_11_ge70 {a b E r d L : Nat}
    (ha9 : 9 ≤ a) (ha11 : a ≤ 11) (hb : 70 ≤ b)
    (hl : L + 2 = a + b) (heq : E = L + d) (hvol : r + E = a * b)
    (h3d : 3 * d < L) (hsq : E < d * d) :
    Corr715 a b E r d L := by
  have hd10 : 10 ≤ d := by
    by_cases h8 : d ≤ 8
    · have : d * d ≤ 8 * 8 := Nat.mul_le_mul h8 h8; omega
    · by_cases h9 : d = 9
      · subst h9; omega
      · omega
  have h4E : 4 * E ≤ r := by
    have : 9 * b ≤ a * b := Nat.mul_le_mul_right b ha9
    omega
  dsimp only [Corr715]
  let k := K715 E r d L
  let t := ceilDiv k (a - 2)
  have hk_lt : 3 * (k * d) < 4 * L + 7 * d :=
    k715_bound_3 (by omega) (by omega) heq h3d h4E
  have ht_lt : t * (a - 2) < k + (a - 2) := ceilDiv_mul_lt (by omega : 0 < a - 2)
  have htd_lt : 21 * (t * d) < 4 * L + 34 * d := by
    have hmul : t * (a - 2) * d < (k + (a - 2)) * d :=
      Nat.mul_lt_mul_of_pos_right ht_lt (by omega)
    have h1 : 3 * (a - 2) * (t * d) = 3 * (t * (a - 2) * d) := by grind
    have h2 : 3 * ((k + (a - 2)) * d) = 3 * (k * d) + 3 * (a - 2) * d := by grind
    have h3 : 21 * (t * d) ≤ 3 * (a - 2) * (t * d) :=
      Nat.mul_le_mul_right (t * d) (by omega)
    have h4 : 3 * (a - 2) * d ≤ 27 * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hmul_k : ∀ c : Nat, c ≤ d → (3 * c) * k ≤ 3 * (k * d) := by
    intro c hc
    have h1 : k * c ≤ k * d := Nat.mul_le_mul_left k hc
    have h2 : (3 * c) * k = 3 * (k * c) := by grind
    omega
  change d ≤ L ∧ 2 * E ≤ r ∧ t * (d + (a - 2)) ≤ b - k ∧ d + (a - 2) + t * d ≤ b - k
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have hdist : t * (d + (a - 2)) = t * d + t * (a - 2) := Nat.mul_add t d (a - 2)
    by_cases hk_le : k ≤ a - 2
    · have ht1 : t ≤ 1 := ceilDiv_le_iff_le_mul (by omega : 0 < a - 2) (by omega)
      have : t * (d + (a - 2)) ≤ d + (a - 2) := by
        have := Nat.mul_le_mul_right (d + (a - 2)) ht1; simpa using this
      omega
    · have h24d : 24 * d ≤ 3 * (k * d) := by
        have h1 : 8 * d ≤ k * d := Nat.mul_le_mul_right d (by omega); omega
      by_cases hk2 : k ≤ 2 * (a - 2)
      · have ht2 : t ≤ 2 := ceilDiv_le_iff_le_mul (by omega : 0 < a - 2) (by omega)
        have : t * (d + (a - 2)) ≤ 2 * (d + (a - 2)) := Nat.mul_le_mul_right (d + (a - 2)) ht2
        by_cases hd16 : d ≤ 16
        · omega
        · have h51k : 51 * k < 4 * L + 7 * d := by have := hmul_k 17 (by omega); omega
          omega
      · have h45d : 45 * d ≤ 3 * (k * d) := by
          have h1 : 15 * d ≤ k * d := Nat.mul_le_mul_right d (by omega); omega
        have h30k : 30 * k < 4 * L + 7 * d := by have := hmul_k 10 hd10; omega
        by_cases hd16 : d ≤ 16
        · have hE256 : E < 256 := by
            have : d * d ≤ 16 * 16 := Nat.mul_le_mul hd16 hd16; omega
          omega
        · have h51k : 51 * k < 4 * L + 7 * d := by have := hmul_k 17 (by omega); omega
          omega
  · by_cases hk_le : k ≤ a - 2
    · have ht1 : t ≤ 1 := ceilDiv_le_iff_le_mul (by omega : 0 < a - 2) (by omega)
      have : t * d ≤ d := by
        have := Nat.mul_le_mul_right d ht1; simpa using this
      omega
    · have h24d : 24 * d ≤ 3 * (k * d) := by
        have h1 : 8 * d ≤ k * d := Nat.mul_le_mul_right d (by omega); omega
      by_cases hk2 : k ≤ 2 * (a - 2)
      · have ht2 : t ≤ 2 := ceilDiv_le_iff_le_mul (by omega : 0 < a - 2) (by omega)
        have : t * d ≤ 2 * d := Nat.mul_le_mul_right d ht2
        by_cases hd13 : d ≤ 13
        · omega
        · by_cases hd16 : d ≤ 16
          · have h42k : 42 * k < 4 * L + 7 * d := by have := hmul_k 14 (by omega); omega
            omega
          · have h51k : 51 * k < 4 * L + 7 * d := by have := hmul_k 17 (by omega); omega
            have hkad : 3 * (a - 1) * d ≤ 3 * (k * d) := by
              have h1 : (a - 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
              have h2 : 3 * (a - 1) * d = 3 * ((a - 1) * d) := by grind
              omega
            have ha_cases : a = 9 ∨ a = 10 ∨ a = 11 := by omega
            rcases ha_cases with rfl | rfl | rfl <;> omega
      · have h45d : 45 * d ≤ 3 * (k * d) := by
          have h1 : 15 * d ≤ k * d := Nat.mul_le_mul_right d (by omega); omega
        have h30k : 30 * k < 4 * L + 7 * d := by have := hmul_k 10 hd10; omega
        by_cases hd16 : d ≤ 16
        · have hE256 : E < 256 := by
            have : d * d ≤ 16 * 16 := Nat.mul_le_mul hd16 hd16; omega
          omega
        · have h51k : 51 * k < 4 * L + 7 * d := by have := hmul_k 17 (by omega); omega
          omega

/-! ### 3. `12 ≤ a ≤ b, 70 ≤ b ≤ 99` → `Corr715 ∨ Cond28` -/

theorem corr715_a12_70_99_16a_lt_5b {a b E r d L : Nat}
    (ha : 12 ≤ a) (hb70 : 70 ≤ b) (hb99 : b ≤ 99) (h516 : 16 * a < 5 * b)
    (hl : L + 2 = a + b) (heq : E = L + d) (hvol : r + E = a * b)
    (h3d : 3 * d < L) (hsq : E < d * d) (hb986 : Bounds986 a b d L) :
    Corr715 a b E r d L := by
  have hd10 : 10 ≤ d := by
    by_cases h8 : d ≤ 8
    · have : d * d ≤ 8 * 8 := Nat.mul_le_mul h8 h8; omega
    · by_cases h9 : d = 9
      · subst h9; omega
      · omega
  have h4E : 4 * E ≤ r := by
    have : 12 * b ≤ a * b := Nat.mul_le_mul_right b ha; omega
  dsimp only [Corr715]
  let k := K715 E r d L
  let t := ceilDiv k (a - 2)
  have hk_lt : 3 * (k * d) < 4 * L + 7 * d :=
    k715_bound_3 (by omega) (by omega) heq h3d h4E
  have h30k : 30 * k < 4 * L + 7 * d := by
    have h1 : k * 10 ≤ k * d := Nat.mul_le_mul_left k hd10
    have h2 : 30 * k = 3 * (k * 10) := by grind
    omega
  have hk20 : k ≤ 20 := by
    by_cases h : 21 ≤ k
    · have h63d : 63 * d ≤ 3 * (k * d) := by
        have h1 : 21 * d ≤ k * d := Nat.mul_le_mul_right d h; omega
      omega
    · omega
  have hmul_k : ∀ c : Nat, c ≤ d → (3 * c) * k ≤ 3 * (k * d) := by
    intro c hc
    have h1 : k * c ≤ k * d := Nat.mul_le_mul_left k hc
    have h2 : (3 * c) * k = 3 * (k * c) := by grind
    omega
  change d ≤ L ∧ 2 * E ≤ r ∧ t * (d + (a - 2)) ≤ b - k ∧ d + (a - 2) + t * d ≤ b - k
  refine ⟨by omega, by omega, ?_, ?_⟩
  · by_cases hk_le : k ≤ a - 2
    · have ht1 : t ≤ 1 := ceilDiv_le_iff_le_mul (by omega : 0 < a - 2) (by omega)
      have : t * (d + (a - 2)) ≤ d + (a - 2) := by
        have := Nat.mul_le_mul_right (d + (a - 2)) ht1; simpa using this
      by_cases ha13 : a ≤ 13
      · omega
      · have h4d : 4 * d < L := hb986 6 (by omega) (by omega) (by omega)
        omega
    · have : 33 * d ≤ 3 * (k * d) := by
        have h1 : 11 * d ≤ k * d := Nat.mul_le_mul_right d (by omega); omega
      have ht2 : t ≤ 2 := ceilDiv_le_iff_le_mul (by omega : 0 < a - 2) (by omega)
      have : t * (d + (a - 2)) ≤ 2 * (d + (a - 2)) := Nat.mul_le_mul_right (d + (a - 2)) ht2
      by_cases ha13 : a ≤ 13
      · omega
      · have h4d : 4 * d < L := hb986 6 (by omega) (by omega) (by omega)
        omega
  · by_cases hk_le : k ≤ a - 2
    · have ht1 : t ≤ 1 := ceilDiv_le_iff_le_mul (by omega : 0 < a - 2) (by omega)
      have : t * d ≤ d := by
        have := Nat.mul_le_mul_right d ht1; simpa using this
      by_cases hd13 : d ≤ 13
      · omega
      · by_cases hd19 : d ≤ 19
        · have h42k : 42 * k < 4 * L + 7 * d := by have := hmul_k 14 (by omega); omega
          by_cases ha13 : a ≤ 13
          · omega
          · have h4d : 4 * d < L := hb986 6 (by omega) (by omega) (by omega)
            omega
        · by_cases hd21 : d ≤ 21
          · have h60k : 60 * k < 4 * L + 7 * d := by have := hmul_k 20 (by omega); omega
            by_cases ha13 : a ≤ 13
            · omega
            · have h4d : 4 * d < L := hb986 6 (by omega) (by omega) (by omega)
              omega
          · by_cases ha13 : a ≤ 13
            · by_cases hd25 : d ≤ 25
              · have h66k : 66 * k < 4 * L + 7 * d := by have := hmul_k 22 (by omega); omega
                omega
              · have h78k : 78 * k < 4 * L + 7 * d := by have := hmul_k 26 (by omega); omega
                omega
            · have h4d : 4 * d < L := hb986 6 (by omega) (by omega) (by omega)
              have hd_cases : d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 ∨ d = 26 ∨
                  d = 27 ∨ d = 28 ∨ d = 29 ∨ d = 30 ∨ d = 31 := by omega
              have hgoal : 2 * d + (a - 2) + k ≤ b := by
                have h4d' : 4 * d < a + b - 2 := by omega
                have hkd' : 3 * (k * d) < 4 * (a + b - 2) + 7 * d := by omega
                clear h3d hsq hb986 h4E hl heq hvol h30k hk20 ht1 this hmul_k hd10 hd13 hd19 ha13 h4d hk_lt
                by_cases hb76 : 76 ≤ b
                · rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
                · have hb_cases : b = 70 ∨ b = 71 ∨ b = 72 ∨ b = 73 ∨ b = 74 ∨ b = 75 := by omega
                  rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
                    (rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
              omega
    · have : 33 * d ≤ 3 * (k * d) := by
        have h1 : 11 * d ≤ k * d := Nat.mul_le_mul_right d (by omega); omega
      have ht2 : t ≤ 2 := ceilDiv_le_iff_le_mul (by omega : 0 < a - 2) (by omega)
      have : t * d ≤ 2 * d := Nat.mul_le_mul_right d ht2
      by_cases ha13 : a ≤ 13
      · omega
      · have h4d : 4 * d < L := hb986 6 (by omega) (by omega) (by omega)
        omega

theorem cond28_of_le_k {b E r d k k0 : Nat}
    (hk : 1 ≤ k) (hkk0 : k ≤ k0) (h : Cond28 b E r d k0) : Cond28 b E r d k := by
  obtain ⟨_, hkd, h1, h2, h3⟩ := h
  have hkd' : k * d ≤ k0 * d := Nat.mul_le_mul_right d hkk0
  have hEk : E - k0 * d ≤ E - k * d := Nat.sub_le_sub_left hkd' E
  have hEE : k * E * E ≤ k0 * E * E :=
    Nat.mul_le_mul_right E (Nat.mul_le_mul_right E hkk0)
  refine ⟨hk, by omega, ?_, ?_, h3⟩
  · exact Nat.le_trans hEE (Nat.le_trans h1 (Nat.mul_le_mul_left (b * d) hEk))
  · exact Nat.le_trans hEE (Nat.le_trans h2 (Nat.mul_le_mul_left r hEk))

theorem cond28_k3_70_99 {a b E r d L : Nat}
    (hab : a ≤ b) (hb70 : 70 ≤ b) (h516 : 5 * b ≤ 16 * a)
    (hl : L + 2 = a + b) (heq : E = L + d) (hvol : r + E = a * b)
    (h3d : 3 * d < L) (hsq : E < d * d) :
    Cond28 b E r d 3 := by
  have hd10 : 10 ≤ d := by
    by_cases h8 : d ≤ 8
    · have : d * d ≤ 8 * 8 := Nat.mul_le_mul h8 h8; omega
    · by_cases h9 : d = 9
      · subst h9; omega
      · omega
  have hlZ : (L : Int) + 2 = (a : Int) + (b : Int) := by omega
  have heqZ : (E : Int) = (L : Int) + (d : Int) := by omega
  have hvolZ : (r : Int) + (E : Int) = (a : Int) * (b : Int) := by
    have : ((r + E : Nat) : Int) = ((a * b : Nat) : Int) := congrArg Int.ofNat hvol
    simpa [Int.natCast_add, Int.natCast_mul] using this
  have hL90 : (90 : Int) ≤ (L : Int) := by omega
  have hab441 : 80 * ((L : Int) + 2) * ((L : Int) + 2) ≤ 441 * (a : Int) * (b : Int) :=
    ab_lower_441_exact (by omega) (by omega) hlZ
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · -- 3 * E * E ≤ b * d * (E - 3 * d), s = 3 * d ∈ [30, L - 1]
    have hQ : (0 : Int) ≤
        ((3 * (b : Int) - 18) * (L : Int)) * (3 * (d : Int)) -
        (2 * (b : Int) + 3) * (3 * (d : Int)) * (3 * (d : Int)) -
        27 * (L : Int) * (L : Int) := by
      apply quad_concave_nonneg (d1 := 30) (d2 := (L : Int) - 1)
      · omega
      · omega
      · omega
      · -- At s1 = 30: 2*b ≥ L + 2 and L ≥ 90
        have hbL : (L : Int) + 2 ≤ 2 * (b : Int) := by omega
        have hc : (0 : Int) ≤ 90 * (L : Int) - 1800 := by omega
        have hmul : (90 * (L : Int) - 1800) * ((L : Int) + 2) ≤
            (90 * (L : Int) - 1800) * (2 * (b : Int)) := Int.mul_le_mul_of_nonneg_left hbL hc
        have hpoly : (0 : Int) ≤ 36 * (L : Int) * (L : Int) - 2700 * (L : Int) - 9000 := by
          have ha1 : 90 * (36 * 90 - 2700) ≤ (L : Int) * (36 * (L : Int) - 2700) := by
            have hid : (L : Int) * (36 * (L : Int) - 2700) - 90 * (36 * 90 - 2700) =
                ((L : Int) - 90) * (36 * (L : Int) + 540) := by grind
            have hnn : (0 : Int) ≤ ((L : Int) - 90) * (36 * (L : Int) + 540) :=
              Int.mul_nonneg (by omega) (by omega)
            omega
          grind
        have hrel : 2 * (((3 * (b : Int) - 18) * (L : Int)) * 30 - (2 * (b : Int) + 3) * 30 * 30 - 27 * (L : Int) * (L : Int)) -
            ((90 * (L : Int) - 1800) * (2 * (b : Int)) - (90 * (L : Int) - 1800) * ((L : Int) + 2)) =
            36 * (L : Int) * (L : Int) - 2700 * (L : Int) - 9000 := by grind
        omega
      · -- At s2 = L - 1: (b - 48)*L^2 + (b + 24)*(L - 2) + 45 ≥ 0 (since b ≥ 70)
        have h1 : (0 : Int) ≤ ((b : Int) - 48) * (L : Int) * (L : Int) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have h2 : (0 : Int) ≤ ((b : Int) + 24) * ((L : Int) - 2) :=
          Int.mul_nonneg (by omega) (by omega)
        have hid2 : ((3 * (b : Int) - 18) * (L : Int)) * ((L : Int) - 1) -
            (2 * (b : Int) + 3) * ((L : Int) - 1) * ((L : Int) - 1) - 27 * (L : Int) * (L : Int) =
            ((b : Int) - 48) * (L : Int) * (L : Int) + ((b : Int) + 24) * ((L : Int) - 2) + 45 := by grind
        omega
    have hid : 9 * ((b : Int) * (d : Int) * ((E : Int) - 3 * (d : Int)) - 3 * (E : Int) * (E : Int)) =
        ((3 * (b : Int) - 18) * (L : Int)) * (3 * (d : Int)) -
        (2 * (b : Int) + 3) * (3 * (d : Int)) * (3 * (d : Int)) -
        27 * (L : Int) * (L : Int) := by grind
    have hZ : (3 : Int) * (E : Int) * (E : Int) ≤ (b : Int) * (d : Int) * ((E : Int) - 3 * (d : Int)) := by omega
    have hsub : ((E - 3 * d : Nat) : Int) = (E : Int) - 3 * (d : Int) := by omega
    have hN : ((3 * E * E : Nat) : Int) ≤ ((b * d * (E - 3 * d) : Nat) : Int) := by
      simp only [Int.natCast_mul]; rw [hsub]; exact hZ
    exact Int.ofNat_le.mp hN
  · -- 3 * E * E ≤ r * (E - 3 * d): decreasing in s = 3*d, check at s = L - 1 using exact 80*(L+2)^2 ≤ 441*a*b
    have hdec : (0 : Int) ≤ ((L : Int) - 1 - 3 * (d : Int)) * (6 * (a : Int) * (b : Int) + 15 * (L : Int) + (L : Int) - 1 + 3 * (d : Int)) :=
      Int.mul_nonneg (by omega) (by
        have : (0 : Int) ≤ 6 * (a : Int) * (b : Int) := Int.mul_nonneg (by omega) (by omega)
        omega)
    have hstep : 9 * ((r : Int) * ((E : Int) - 3 * (d : Int)) - 3 * (E : Int) * (E : Int)) -
        ((3 * (L : Int) + 6) * (a : Int) * (b : Int) - (52 * (L : Int) * (L : Int) - 17 * (L : Int) + 1)) =
        ((L : Int) - 1 - 3 * (d : Int)) * (6 * (a : Int) * (b : Int) + 15 * (L : Int) + (L : Int) - 1 + 3 * (d : Int)) := by
      grind
    have hmul : (3 * (L : Int) + 6) * (80 * ((L : Int) + 2) * ((L : Int) + 2)) ≤
        (3 * (L : Int) + 6) * (441 * (a : Int) * (b : Int)) :=
      Int.mul_le_mul_of_nonneg_left hab441 (by omega)
    have hpoly : (0 : Int) ≤ (3 * (L : Int) + 6) * (80 * ((L : Int) + 2) * ((L : Int) + 2)) -
        441 * (52 * (L : Int) * (L : Int) - 17 * (L : Int) + 1) := by
      have hfac : (3 * (L : Int) + 6) * (80 * ((L : Int) + 2) * ((L : Int) + 2)) -
          441 * (52 * (L : Int) * (L : Int) - 17 * (L : Int) + 1) =
          ((L : Int) - 90) * (240 * (L : Int) * (L : Int) + 108 * (L : Int) + 20097) + 1810209 := by grind
      have hpos : (0 : Int) ≤ 240 * (L : Int) * (L : Int) + 108 * (L : Int) + 20097 := by
        have : (0 : Int) ≤ 240 * (L : Int) * (L : Int) := Int.mul_nonneg (by omega) (by omega)
        omega
      have hnn : (0 : Int) ≤ ((L : Int) - 90) * (240 * (L : Int) * (L : Int) + 108 * (L : Int) + 20097) :=
        Int.mul_nonneg (by omega) hpos
      omega
    have h441 : (0 : Int) ≤ 441 * ((3 * (L : Int) + 6) * (a : Int) * (b : Int) - (52 * (L : Int) * (L : Int) - 17 * (L : Int) + 1)) := by
      have hid4 : 441 * ((3 * (L : Int) + 6) * (a : Int) * (b : Int) - (52 * (L : Int) * (L : Int) - 17 * (L : Int) + 1)) =
          (3 * (L : Int) + 6) * (441 * (a : Int) * (b : Int)) - 441 * (52 * (L : Int) * (L : Int) - 17 * (L : Int) + 1) := by grind
      omega
    have hZ : (3 : Int) * (E : Int) * (E : Int) ≤ (r : Int) * ((E : Int) - 3 * (d : Int)) := by omega
    have hsub : ((E - 3 * d : Nat) : Int) = (E : Int) - 3 * (d : Int) := by omega
    have hN : ((3 * E * E : Nat) : Int) ≤ ((r * (E - 3 * d) : Nat) : Int) := by
      simp only [Int.natCast_mul]; rw [hsub]; exact hZ
    exact Int.ofNat_le.mp hN
  · -- E * E ≤ r * d, s = 3 * d ∈ [30, L - 1]
    have hab80 : 80 * (L : Int) * (L : Int) ≤ 441 * (a : Int) * (b : Int) := by
      have : 80 * ((L : Int) + 2) * ((L : Int) + 2) - 80 * (L : Int) * (L : Int) = 320 * (L : Int) + 320 := by grind
      omega
    have hQ : (0 : Int) ≤
        (3 * (a : Int) * (b : Int) - 9 * (L : Int)) * (3 * (d : Int)) -
        (2 : Int) * (3 * (d : Int)) * (3 * (d : Int)) -
        9 * (L : Int) * (L : Int) := by
      apply quad_concave_nonneg (d1 := 30) (d2 := (L : Int) - 1)
      · omega
      · omega
      · omega
      · -- At s1 = 30: 441*Q(30) ≥ 3231*L^2 - 119070*L - 793800 > 0 for L ≥ 90
        have h1 : (0 : Int) ≤ 3231 * (L : Int) * (L : Int) - 119070 * (L : Int) - 793800 := by
          have ha1 : 90 * (3231 * 90 - 119070) ≤ (L : Int) * (3231 * (L : Int) - 119070) := by
            have hid : (L : Int) * (3231 * (L : Int) - 119070) - 90 * (3231 * 90 - 119070) =
                ((L : Int) - 90) * (3231 * (L : Int) + 171720) := by grind
            have hnn : (0 : Int) ≤ ((L : Int) - 90) * (3231 * (L : Int) + 171720) :=
              Int.mul_nonneg (by omega) (by omega)
            omega
          grind
        have hid : 441 * ((3 * (a : Int) * (b : Int) - 9 * (L : Int)) * 30 - 2 * 30 * 30 - 9 * (L : Int) * (L : Int)) =
            90 * (441 * (a : Int) * (b : Int) - 80 * (L : Int) * (L : Int)) +
            (3231 * (L : Int) * (L : Int) - 119070 * (L : Int) - 793800) := by grind
        omega
      · -- At s2 = L - 1: 441*Q(L-1) ≥ (240*L - 9060)*L^2 + 5733*L - 882 > 0 for L ≥ 90
        have hmul : 3 * ((L : Int) - 1) * (80 * (L : Int) * (L : Int)) ≤
            3 * ((L : Int) - 1) * (441 * (a : Int) * (b : Int)) :=
          Int.mul_le_mul_of_nonneg_left hab80 (by omega)
        have h1 : (0 : Int) ≤ (240 * (L : Int) - 9060) * (L : Int) * (L : Int) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have hid : 441 * ((3 * (a : Int) * (b : Int) - 9 * (L : Int)) * ((L : Int) - 1) -
            2 * ((L : Int) - 1) * ((L : Int) - 1) - 9 * (L : Int) * (L : Int)) =
            (3 * ((L : Int) - 1) * (441 * (a : Int) * (b : Int)) - 3 * ((L : Int) - 1) * (80 * (L : Int) * (L : Int))) +
            (240 * (L : Int) - 9060) * (L : Int) * (L : Int) + 5733 * (L : Int) - 882 := by grind
        omega
    have hid : 9 * ((r : Int) * (d : Int) - (E : Int) * (E : Int)) =
        (3 * (a : Int) * (b : Int) - 9 * (L : Int)) * (3 * (d : Int)) -
        (2 : Int) * (3 * (d : Int)) * (3 * (d : Int)) -
        9 * (L : Int) * (L : Int) := by grind
    have hZ : (E : Int) * (E : Int) ≤ (r : Int) * (d : Int) := by omega
    have hN : ((E * E : Nat) : Int) ≤ ((r * d : Nat) : Int) := by
      simp only [Int.natCast_mul]; exact hZ
    exact Int.ofNat_le.mp hN

theorem cond28_k4_70_99 {a b E r d L : Nat}
    (hab : a ≤ b) (hb70 : 70 ≤ b) (h516 : 5 * b ≤ 16 * a)
    (h2ab : 2 * a < b) (h2d : 2 * d ≤ b - 2 * a + 6)
    (hl : L + 2 = a + b) (heq : E = L + d) (hvol : r + E = a * b)
    (h3d : 3 * d < L) (hsq : E < d * d) :
    Cond28 b E r d 4 := by
  have hd10 : 10 ≤ d := by
    by_cases h8 : d ≤ 8
    · have : d * d ≤ 8 * 8 := Nat.mul_le_mul h8 h8; omega
    · by_cases h9 : d = 9
      · subst h9; omega
      · omega
  have hlZ : (L : Int) + 2 = (a : Int) + (b : Int) := by omega
  have heqZ : (E : Int) = (L : Int) + (d : Int) := by omega
  have hvolZ : (r : Int) + (E : Int) = (a : Int) * (b : Int) := by
    have : ((r + E : Nat) : Int) = ((a * b : Nat) : Int) := congrArg Int.ofNat hvol
    simpa [Int.natCast_add, Int.natCast_mul] using this
  have hL90 : (90 : Int) ≤ (L : Int) := by omega
  have h4d : 4 * d < E := by omega
  let u : Int := 16 * (a : Int) - 5 * (b : Int)
  let v : Int := (b : Int) - 2 * (a : Int)
  have hu : 0 ≤ u := by omega
  have hv14 : 14 ≤ v := by omega
  have huv : 210 ≤ u + 8 * v := by omega
  refine ⟨by omega, h4d, ?_, ?_, ?_⟩
  · -- 4 * E * E ≤ b * d * (E - 4 * d), s = 2 * d ∈ [20, v + 6]
    have hQ : (0 : Int) ≤
        ((2 * (b : Int) - 16) * (L : Int)) * (2 * (d : Int)) -
        (3 * (b : Int) + 4) * (2 * (d : Int)) * (2 * (d : Int)) -
        16 * (L : Int) * (L : Int) := by
      apply quad_concave_nonneg (d1 := 20) (d2 := (b : Int) - 2 * (a : Int) + 6)
      · omega
      · omega
      · omega
      · -- At s1 = 20: split L ≥ 105 vs 90 ≤ L ≤ 104
        have hc : (0 : Int) ≤ 40 * (L : Int) - 1200 := by omega
        by_cases hL105 : 105 ≤ (L : Int)
        · have hbL : 2 * (L : Int) + 5 ≤ 3 * (b : Int) := by omega
          have hmul : (40 * (L : Int) - 1200) * (2 * (L : Int) + 5) ≤
              (40 * (L : Int) - 1200) * (3 * (b : Int)) := Int.mul_le_mul_of_nonneg_left hbL hc
          have ha1 : 105 * (32 * 105 - 3160) ≤ (L : Int) * (32 * (L : Int) - 3160) := by
            have hid : (L : Int) * (32 * (L : Int) - 3160) - 105 * (32 * 105 - 3160) =
                ((L : Int) - 105) * (32 * (L : Int) + 200) := by grind
            have hnn : (0 : Int) ≤ ((L : Int) - 105) * (32 * (L : Int) + 200) :=
              Int.mul_nonneg (by omega) (by omega)
            omega
          have hrel : 3 * (((2 * (b : Int) - 16) * (L : Int)) * 20 - (3 * (b : Int) + 4) * 20 * 20 - 16 * (L : Int) * (L : Int)) -
              ((40 * (L : Int) - 1200) * (3 * (b : Int)) - (40 * (L : Int) - 1200) * (2 * (L : Int) + 5)) =
              (L : Int) * (32 * (L : Int) - 3160) - 10800 := by grind
          omega
        · by_cases hL100 : (L : Int) < 100
          · have hmul70 : (40 * (L : Int) - 1200) * 70 ≤ (40 * (L : Int) - 1200) * (b : Int) :=
              Int.mul_le_mul_of_nonneg_left (by omega) hc
            have hq : (0 : Int) ≤ 2480 * (L : Int) - 16 * (L : Int) * (L : Int) - 85600 :=
              quad_concave_nonneg (A := 16) (B := 2480) (C := 85600) (d1 := 90) (d2 := 99)
                (by omega) (by omega) (by omega) (by omega) (by omega)
            have hid : ((2 * (b : Int) - 16) * (L : Int)) * 20 - (3 * (b : Int) + 4) * 20 * 20 - 16 * (L : Int) * (L : Int) =
                ((40 * (L : Int) - 1200) * (b : Int) - (40 * (L : Int) - 1200) * 70) +
                (2480 * (L : Int) - 16 * (L : Int) * (L : Int) - 85600) := by grind
            omega
          · have h71 : 71 ≤ (b : Int) := by omega
            have hmul71 : (40 * (L : Int) - 1200) * 71 ≤ (40 * (L : Int) - 1200) * (b : Int) :=
              Int.mul_le_mul_of_nonneg_left h71 hc
            have hq : (0 : Int) ≤ 2520 * (L : Int) - 16 * (L : Int) * (L : Int) - 86800 :=
              quad_concave_nonneg (A := 16) (B := 2520) (C := 86800) (d1 := 100) (d2 := 104)
                (by omega) (by omega) (by omega) (by omega) (by omega)
            have hid : ((2 * (b : Int) - 16) * (L : Int)) * 20 - (3 * (b : Int) + 4) * 20 * 20 - 16 * (L : Int) * (L : Int) =
                ((40 * (L : Int) - 1200) * (b : Int) - (40 * (L : Int) - 1200) * 71) +
                (2520 * (L : Int) - 16 * (L : Int) * (L : Int) - 86800) := by grind
            omega
      · -- At s2 = v + 6: 108 * Q4_1(s2) in (u, v) with u ≥ 0, v ≥ 14, u + 8*v ≥ 210
        have h108 : 108 * (((2 * (b : Int) - 16) * (L : Int)) * ((b : Int) - 2 * (a : Int) + 6) -
            (3 * (b : Int) + 4) * ((b : Int) - 2 * (a : Int) + 6) * ((b : Int) - 2 * (a : Int) + 6) -
            16 * (L : Int) * (L : Int)) =
            (36 * v - 216) * u * u + (432 * v * v - 5112 * v - 6480) * u +
            (1152 * v * v * v - 27072 * v * v - 51840 * v - 1728) := by
          dsimp only [u, v]; grind
        by_cases hv26 : 26 ≤ v
        · have hc1 : 0 ≤ 432 * v * v - 5112 * v - 6480 := by
            have : 432 * v * v - 5112 * v - 6480 = (v - 26) * (432 * v + 6120) + 152640 := by grind
            have hnn : 0 ≤ (v - 26) * (432 * v + 6120) := Int.mul_nonneg (by omega) (by omega)
            omega
          have ht1 : 0 ≤ (36 * v - 216) * u * u :=
            Int.mul_nonneg (Int.mul_nonneg (by omega) hu) hu
          have ht2 : 0 ≤ (432 * v * v - 5112 * v - 6480) * u :=
            Int.mul_nonneg hc1 hu
          have ht3 : 0 ≤ 1152 * v * v * v - 27072 * v * v - 51840 * v - 1728 := by
            have hfac : 1152 * v * v * v - 27072 * v * v - 51840 * v - 1728 =
                (v - 26) * (1152 * v * v + 2880 * v + 23040) + 597312 := by grind
            have hpos : 0 ≤ 1152 * v * v + 2880 * v + 23040 := by
              have : 0 ≤ 1152 * v * v := Int.mul_nonneg (by omega) (by omega)
              omega
            have hnn : 0 ≤ (v - 26) * (1152 * v * v + 2880 * v + 23040) :=
              Int.mul_nonneg (by omega) hpos
            omega
          omega
        · -- 14 ≤ v ≤ 25 and u ≥ 210 - 8*v (write u = w + (210 - 8*v), w ≥ 0)
          -- Substitute directly for each of the 12 integer values v ∈ [14, 25]!
          let w : Int := u - (210 - 8 * v)
          have hw : 0 ≤ w := by omega
          have hw2 : 0 ≤ w * w := Int.mul_nonneg hw hw
          have hu_eq : u = w + (210 - 8 * v) := by omega
          -- On 14 ≤ v ≤ 25, expand in w: A2(v)*w^2 + A1(v)*w + A0(v), all 3 coefficients > 0!
          have hv_cases : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨
              v = 20 ∨ v = 21 ∨ v = 22 ∨ v = 23 ∨ v = 24 ∨ v = 25 := by omega
          rcases hv_cases with h | h | h | h | h | h | h | h | h | h | h | h <;>
            (rw [hu_eq, h] at h108;
             have hpos : (0 : Int) ≤ (36 * v - 216) * u * u + (432 * v * v - 5112 * v - 6480) * u +
                 (1152 * v * v * v - 27072 * v * v - 51840 * v - 1728) := by
               rw [hu_eq, h]; grind
             rw [hu_eq, h] at hpos; omega)
    have hid : 4 * ((b : Int) * (d : Int) * ((E : Int) - 4 * (d : Int)) - 4 * (E : Int) * (E : Int)) =
        ((2 * (b : Int) - 16) * (L : Int)) * (2 * (d : Int)) -
        (3 * (b : Int) + 4) * (2 * (d : Int)) * (2 * (d : Int)) -
        16 * (L : Int) * (L : Int) := by grind
    have hZ : (4 : Int) * (E : Int) * (E : Int) ≤ (b : Int) * (d : Int) * ((E : Int) - 4 * (d : Int)) := by omega
    have hsub : ((E - 4 * d : Nat) : Int) = (E : Int) - 4 * (d : Int) := by omega
    have hN : ((4 * E * E : Nat) : Int) ≤ ((b * d * (E - 4 * d) : Nat) : Int) := by
      simp only [Int.natCast_mul]; rw [hsub]; exact hZ
    exact Int.ofNat_le.mp hN
  · -- 4 * E * E ≤ r * (E - 4 * d): decreasing in s = 2*d, check at s2 = v + 6
    have hdec : (0 : Int) ≤ (v + 6 - 2 * (d : Int)) * (6 * (a : Int) * (b : Int) + 12 * (L : Int) + v + 6 + 2 * (d : Int)) :=
      Int.mul_nonneg (by omega) (by
        have : (0 : Int) ≤ 6 * (a : Int) * (b : Int) := Int.mul_nonneg (by omega) (by omega)
        omega)
    have hstep : 4 * ((r : Int) * ((E : Int) - 4 * (d : Int)) - 4 * (E : Int) * (E : Int)) -
        ((4 * (L : Int) - 6 * (v + 6)) * (a : Int) * (b : Int) - (20 * (L : Int) * (L : Int) + 12 * (L : Int) * (v + 6) + (v + 6) * (v + 6))) =
        (v + 6 - 2 * (d : Int)) * (6 * (a : Int) * (b : Int) + 12 * (L : Int) + v + 6 + 2 * (d : Int)) := by
      grind
    have h108 : 108 * ((4 * (L : Int) - 6 * (v + 6)) * (a : Int) * (b : Int) -
        (20 * (L : Int) * (L : Int) + 12 * (L : Int) * (v + 6) + (v + 6) * (v + 6))) =
        12 * u * u * u + (204 * v - 804) * u * u + (1104 * v * v - 11640 * v + 432) * u +
        (1920 * v * v * v - 41664 * v * v + 4320 * v + 3024) := by
      dsimp only [u, v]; grind
    have hc0 : 0 ≤ 12 * u * u * u :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hu) hu) hu
    have h108_nn : 0 ≤ 12 * u * u * u + (204 * v - 804) * u * u + (1104 * v * v - 11640 * v + 432) * u +
        (1920 * v * v * v - 41664 * v * v + 4320 * v + 3024) := by
      by_cases hv26 : 26 ≤ v
      · have hc1 : 0 ≤ 1104 * v * v - 11640 * v + 432 := by
          have : 1104 * v * v - 11640 * v + 432 = (v - 26) * (1104 * v + 17064) + 444096 := by grind
          have hnn : 0 ≤ (v - 26) * (1104 * v + 17064) := Int.mul_nonneg (by omega) (by omega)
          omega
        have ht1 : 0 ≤ (204 * v - 804) * u * u :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) hu) hu
        have ht2 : 0 ≤ (1104 * v * v - 11640 * v + 432) * u :=
          Int.mul_nonneg hc1 hu
        have ht3 : 0 ≤ 1920 * v * v * v - 41664 * v * v + 4320 * v + 3024 := by
          have hfac : 1920 * v * v * v - 41664 * v * v + 4320 * v + 3024 =
              (v - 26) * (1920 * v * v + 8256 * v + 218976) + 5696400 := by grind
          have hpos : 0 ≤ 1920 * v * v + 8256 * v + 218976 := by
            have : 0 ≤ 1920 * v * v := Int.mul_nonneg (by omega) (by omega)
            omega
          have hnn : 0 ≤ (v - 26) * (1920 * v * v + 8256 * v + 218976) :=
            Int.mul_nonneg (by omega) hpos
          omega
        omega
      · let w : Int := u - (210 - 8 * v)
        have hw : 0 ≤ w := by omega
        have hw2 : 0 ≤ w * w := Int.mul_nonneg hw hw
        have hw3 : 0 ≤ w * w * w := Int.mul_nonneg hw2 hw
        have hu_eq : u = w + (210 - 8 * v) := by omega
        have hv_cases : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨
            v = 20 ∨ v = 21 ∨ v = 22 ∨ v = 23 ∨ v = 24 ∨ v = 25 := by omega
        rcases hv_cases with h | h | h | h | h | h | h | h | h | h | h | h <;>
          (rw [hu_eq, h]; grind)
    have hZ : (4 : Int) * (E : Int) * (E : Int) ≤ (r : Int) * ((E : Int) - 4 * (d : Int)) := by omega
    have hsub : ((E - 4 * d : Nat) : Int) = (E : Int) - 4 * (d : Int) := by omega
    have hN : ((4 * E * E : Nat) : Int) ≤ ((r * (E - 4 * d) : Nat) : Int) := by
      simp only [Int.natCast_mul]; rw [hsub]; exact hZ
    exact Int.ofNat_le.mp hN
  · exact (cond28_k3_70_99 hab hb70 h516 hl heq hvol h3d hsq).2.2.2.2

theorem cond28_a12_70_99_5b_le_16a {a b E r d L : Nat}
    (ha : 12 ≤ a) (hab : a ≤ b) (hb70 : 70 ≤ b) (hb99 : b ≤ 99) (h516 : 5 * b ≤ 16 * a)
    (hl : L + 2 = a + b) (heq : E = L + d) (hvol : r + E = a * b)
    (h3d : 3 * d < L) (hsq : E < d * d) :
    2 ≤ d ∧ d ≤ b - 2 ∧ Cond28 b E r d (K74 a b E d) := by
  have hd10 : 10 ≤ d := by
    by_cases h8 : d ≤ 8
    · have : d * d ≤ 8 * 8 := Nat.mul_le_mul h8 h8; omega
    · by_cases h9 : d = 9
      · subst h9; omega
      · omega
  have hHpos : 0 < min (d + a - 3) (b - 1) := by omega
  have hk1 : 1 ≤ K74 a b E d := ceilDiv_pos (by omega) hHpos
  have hk4 : K74 a b E d ≤ 4 := by
    refine ceilDiv_le_iff_le_mul hHpos ?_
    by_cases hmin : d + a - 3 ≤ b - 1
    · rw [Nat.min_eq_left hmin]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  by_cases hk3 : K74 a b E d ≤ 3
  · exact ⟨by omega, by omega, cond28_of_le_k hk1 hk3 (cond28_k3_70_99 hab hb70 h516 hl heq hvol h3d hsq)⟩
  · have hk4eq : K74 a b E d = 4 := by omega
    have hHlt : 3 * min (d + a - 3) (b - 1) < E := by
      by_cases hle : E ≤ 3 * min (d + a - 3) (b - 1)
      · have := ceilDiv_le_iff_le_mul hHpos hle
        change K74 a b E d ≤ 3 at this; omega
      · omega
    have hmin : d + a - 3 ≤ b - 1 := by
      by_cases h : b - 1 < d + a - 3
      · rw [Nat.min_eq_right (by omega)] at hHlt; omega
      · omega
    rw [Nat.min_eq_left hmin] at hHlt
    have h2ab : 2 * a < b := by omega
    have h2d : 2 * d ≤ b - 2 * a + 6 := by omega
    rw [hk4eq]
    exact ⟨by omega, by omega, cond28_k4_70_99 hab hb70 h516 h2ab h2d hl heq hvol h3d hsq⟩

/-- **Combined Stage 18 Core Theorem for `12 ≤ a, 70 ≤ b ≤ 99`**:
    Closes EVERY `(a, b, c)` with `12 ≤ a ≤ b, 70 ≤ b ≤ 99` by either `Corr715`
    or `2 ≤ d ≤ b - 2 ∧ Cond28` (zero exceptions!). -/
theorem small_b_a12_70_99 {a b E r d L : Nat}
    (ha : 12 ≤ a) (hab : a ≤ b) (hb70 : 70 ≤ b) (hb99 : b ≤ 99)
    (hl : L + 2 = a + b) (heq : E = L + d) (hvol : r + E = a * b)
    (h3d : 3 * d < L) (hsq : E < d * d) (hb986 : Bounds986 a b d L) :
    Corr715 a b E r d L ∨ (2 ≤ d ∧ d ≤ b - 2 ∧ Cond28 b E r d (K74 a b E d)) := by
  by_cases h516 : 5 * b ≤ 16 * a
  · exact Or.inr (cond28_a12_70_99_5b_le_16a ha hab hb70 hb99 h516 hl heq hvol h3d hsq)
  · exact Or.inl (corr715_a12_70_99_16a_lt_5b ha hb70 hb99 (by omega) hl heq hvol h3d hsq hb986)

#print axioms corr715_a8_ge90
#print axioms corr715_a9_11_ge70
#print axioms small_b_a12_70_99

end RectangularH3.GeminiU2.Rest5Core
