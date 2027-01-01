/-
  Stage 17 (Gemini): Independent Lean 4.33.1 Core for the `b ≤ 500` Residual (`a ≥ 12, 100 ≤ b ≤ 500`).

  This file is 100% self-contained (zero Mathlib imports, pure Lean 4.33.1 `Init`)
  and is designed for strict compilation and independent `leanchecker -v` verification.

  Main Theorems:
    1. `quad_concave_nonneg`: Elementary integer lemma that a concave quadratic
       `Q(d) = B*d - A*d^2 - C` (`A ≥ 0`) is nonnegative on `[d1, d2]` if it is
       nonnegative at the two endpoints `d1, d2`.
    2. `cond28_of_5b_le_16a`: For ALL `12 ≤ a ≤ b`, `100 ≤ b ≤ 500`, `5 * b ≤ 16 * a`,
       `L + 2 = a + b`, `E = L + d`, `r + E = a * b`, `E < d * d`, `3 * d < L`,
       proves `2 ≤ d ∧ d ≤ b - 2 ∧ Cond28 b E r d (K74 a b E d)`.
       (No `Bounds986` needed; uses `quad_concave_nonneg` with `d1 = 12` and
       the upper endpoints `3*d ≤ L - 1` / `2*d ≤ b - 2*a + 6`, plus the exact
       algebraic identity `441*a*b - 80*(a+b)^2 = (16*a - 5*b)*(16*b - 5*a) ≥ 0`.)
    3. `corr715_of_16a_lt_5b`: For ALL `12 ≤ a`, `16 * a < 5 * b`, `100 ≤ b`,
       `L + 2 = a + b`, `E = L + d`, `r + E = a * b`, `E < d * d`, `3 * d < L`,
       `Bounds986 a b d L`, proves `Corr715 a b E r d L` (already eliminated in
       `after1329 S` via `¬ready1241`).
    4. `small_b_a12_ge_100`: Combines (2) and (3) to close EVERY `(a, b, c)` with
       `12 ≤ a ≤ b` and `100 ≤ b ≤ 500` by either `Corr715` (`False` in `after1329 S`)
       or `2 ≤ d ≤ b - 2 ∧ Cond28` (hence `Thm74Inequality` via `GeminiF2Core.cor75_of_cond28`),
       reducing `RestObligation4` (`b ≤ 500`) to `RestObligation5`:
       `(5 ≤ a ≤ 11 ∧ b ≤ 500) ∨ (12 ≤ a ∧ b ≤ 99)`.
-/

namespace RectangularH3.GeminiU2.SmallBCore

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

/-! ### Basic ceiling-division helpers -/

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

/-! ### 1. Concave Quadratic Endpoint Lemma (Integer) -/

/-- If `A ≥ 0` and `d1 ≤ d ≤ d2`, then `Q(d) = B*d - A*d^2 - C ≥ 0` whenever
    `Q(d1) ≥ 0` and `Q(d2) ≥ 0`. -/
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

/-- Exact quadratic identity: when `5*b ≤ 16*a` and `a ≤ b` and `L + 2 = a + b`,
    `80 * L^2 ≤ 441 * a * b`. -/
theorem ab_lower_441 {a b L : Int} (hab : a ≤ b) (h516 : 5 * b ≤ 16 * a)
    (hL : 0 ≤ L) (hl : L + 2 = a + b) :
    80 * L * L ≤ 441 * a * b := by
  have h1 : 0 ≤ (16 * a - 5 * b) * (16 * b - 5 * a) :=
    Int.mul_nonneg (by omega) (by omega)
  have h2 : 441 * a * b - 80 * (L + 2) * (L + 2) = (16 * a - 5 * b) * (16 * b - 5 * a) := by
    grind
  have h3 : 80 * L * L ≤ 80 * (L + 2) * (L + 2) := by
    have : 80 * (L + 2) * (L + 2) - 80 * L * L = 320 * L + 320 := by grind
    omega
  omega

/-! ### 2. Part A: `5 * b ≤ 16 * a` and `100 ≤ b ≤ 500` → `Cond28` -/

/-- `K74 a b E d ≤ 3` when `b ≤ 2 * a`, `12 ≤ a ≤ b`, `100 ≤ b`, `E < d^2`, `3 * d < L`. -/
theorem k74_le_3_of_b_le_2a {a b E d L : Nat}
    (ha : 12 ≤ a) (hab : a ≤ b) (hb : 100 ≤ b) (hb2a : b ≤ 2 * a)
    (hl : L + 2 = a + b) (heq : E = L + d) (h3d : 3 * d < L) (hsq : E < d * d) :
    1 ≤ K74 a b E d ∧ K74 a b E d ≤ 3 := by
  have hd12 : 12 ≤ d := by
    by_cases h : d ≤ 11
    · have : d * d ≤ 11 * 11 := Nat.mul_le_mul h h
      omega
    · omega
  have hHpos : 0 < min (d + a - 3) (b - 1) := by omega
  refine ⟨ceilDiv_pos (by omega) hHpos, ceilDiv_le_iff_le_mul hHpos ?_⟩
  by_cases hmin : d + a - 3 ≤ b - 1
  · rw [Nat.min_eq_left hmin]; omega
  · rw [Nat.min_eq_right (by omega)]; omega

/-- `K74 a b E d ≤ 4` when `5 * b ≤ 16 * a`, `12 ≤ a ≤ b`, `100 ≤ b ≤ 500`, `E < d^2`, `3 * d < L`. -/
theorem k74_le_4_of_5b_le_16a {a b E d L : Nat}
    (ha : 12 ≤ a) (hab : a ≤ b) (hb : 100 ≤ b) (hb500 : b ≤ 500) (h516 : 5 * b ≤ 16 * a)
    (hl : L + 2 = a + b) (heq : E = L + d) (h3d : 3 * d < L) (hsq : E < d * d) :
    1 ≤ K74 a b E d ∧ K74 a b E d ≤ 4 := by
  by_cases hb2a : b ≤ 2 * a
  · obtain ⟨h1, h3⟩ := k74_le_3_of_b_le_2a ha hab hb hb2a hl heq h3d hsq
    exact ⟨h1, by omega⟩
  · have ha32 : 32 ≤ a := by omega
    have hHpos : 0 < min (d + a - 3) (b - 1) := by omega
    refine ⟨ceilDiv_pos (by omega) hHpos, ceilDiv_le_iff_le_mul hHpos ?_⟩
    by_cases hmin : d + a - 3 ≤ b - 1
    · rw [Nat.min_eq_left hmin]
      have h15d : a + 50 ≤ 15 * d := by
        by_cases ha100 : a ≤ 100
        · have hd12 : 12 ≤ d := by
            by_cases h : d ≤ 11
            · have : d * d ≤ 11 * 11 := Nat.mul_le_mul h h; omega
            · omega
          omega
        · by_cases ha180 : a ≤ 180
          · have hd18 : 18 ≤ d := by
              by_cases h : d ≤ 17
              · have : d * d ≤ 17 * 17 := Nat.mul_le_mul h h; omega
              · omega
            omega
          · have hd24 : 24 ≤ d := by
              by_cases h : d ≤ 23
              · have : d * d ≤ 23 * 23 := Nat.mul_le_mul h h; omega
              · omega
            omega
      omega
    · rw [Nat.min_eq_right (by omega)]; omega

/-- Monotonicity of `Cond28` in `k` (smaller `k` is easier). -/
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

/-- Core `Cond28` verification for `k0 = 3` on `100 ≤ b`, `a ≤ b`, `5 * b ≤ 16 * a`,
    `3 * d < L`, `E < d^2`. (No upper bound on `b` needed!) -/
theorem cond28_k3 {a b E r d L : Nat}
    (hab : a ≤ b) (hb : 100 ≤ b) (h516 : 5 * b ≤ 16 * a)
    (hl : L + 2 = a + b) (heq : E = L + d) (hvol : r + E = a * b)
    (h3d : 3 * d < L) (hsq : E < d * d) :
    Cond28 b E r d 3 := by
  have hd12 : 12 ≤ d := by
    by_cases h : d ≤ 11
    · have : d * d ≤ 11 * 11 := Nat.mul_le_mul h h; omega
    · omega
  have hlZ : (L : Int) + 2 = (a : Int) + (b : Int) := by omega
  have heqZ : (E : Int) = (L : Int) + (d : Int) := by omega
  have hvolZ : (r : Int) + (E : Int) = (a : Int) * (b : Int) := by
    have : ((r + E : Nat) : Int) = ((a * b : Nat) : Int) := by exact congrArg Int.ofNat hvol
    simpa [Int.natCast_add, Int.natCast_mul] using this
  have hL130 : (130 : Int) ≤ (L : Int) := by omega
  have hab441 : 80 * (L : Int) * (L : Int) ≤ 441 * (a : Int) * (b : Int) :=
    ab_lower_441 (by omega) (by omega) (by omega) hlZ
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · -- 3 * E * E ≤ b * d * (E - 3 * d), scaled by 9 with s = 3 * d ∈ [36, L - 1]
    have hQ : (0 : Int) ≤
        ((3 * (b : Int) - 18) * (L : Int)) * (3 * (d : Int)) -
        (2 * (b : Int) + 3) * (3 * (d : Int)) * (3 * (d : Int)) -
        27 * (L : Int) * (L : Int) := by
      apply quad_concave_nonneg (d1 := 36) (d2 := (L : Int) - 1)
      · omega
      · omega
      · omega
      · -- At s1 = 36: 2*b ≥ L + 2 and L ≥ 130
        have hbL : (L : Int) + 2 ≤ 2 * (b : Int) := by omega
        have hc : (0 : Int) ≤ 108 * (L : Int) - 2592 := by omega
        have hmul : (108 * (L : Int) - 2592) * ((L : Int) + 2) ≤
            (108 * (L : Int) - 2592) * (2 * (b : Int)) := Int.mul_le_mul_of_nonneg_left hbL hc
        have hpoly : (0 : Int) ≤ 54 * (L : Int) * (L : Int) - 3672 * (L : Int) - 12960 := by
          have h1 : (0 : Int) ≤ (L : Int) * (54 * (L : Int) - 3672) :=
            Int.mul_nonneg (by omega) (by omega)
          have h2 : 130 * (54 * 130 - 3672) ≤ (L : Int) * (54 * (L : Int) - 3672) := by
            have : (L : Int) * (54 * (L : Int) - 3672) - 130 * (54 * 130 - 3672) =
                ((L : Int) - 130) * (54 * (L : Int) + 3348) := by grind
            have hnn : (0 : Int) ≤ ((L : Int) - 130) * (54 * (L : Int) + 3348) :=
              Int.mul_nonneg (by omega) (by omega)
            omega
          grind
        have hrel : 2 * (((3 * (b : Int) - 18) * (L : Int)) * 36 - (2 * (b : Int) + 3) * 36 * 36 - 27 * (L : Int) * (L : Int)) -
            ((108 * (L : Int) - 2592) * (2 * (b : Int)) - (108 * (L : Int) - 2592) * ((L : Int) + 2)) =
            54 * (L : Int) * (L : Int) - 3672 * (L : Int) - 12960 := by grind
        omega
      · -- At s2 = L - 1: (b - 48)*L^2 + (b + 24)*L - (2*b + 3) ≥ 0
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
  · -- 3 * E * E ≤ r * (E - 3 * d): strictly decreasing in s = 3*d, check at s = L - 1!
    have hsle : 3 * (d : Int) ≤ (L : Int) - 1 := by omega
    have hdec : (0 : Int) ≤ ((L : Int) - 1 - 3 * (d : Int)) * (6 * (a : Int) * (b : Int) + 15 * (L : Int) + (L : Int) - 1 + 3 * (d : Int)) :=
      Int.mul_nonneg (by omega) (by
        have : (0 : Int) ≤ 6 * (a : Int) * (b : Int) := Int.mul_nonneg (by omega) (by omega)
        omega)
    have hstep : 9 * ((r : Int) * ((E : Int) - 3 * (d : Int)) - 3 * (E : Int) * (E : Int)) -
        ((3 * (L : Int) + 6) * (a : Int) * (b : Int) - (52 * (L : Int) * (L : Int) - 17 * (L : Int) + 1)) =
        ((L : Int) - 1 - 3 * (d : Int)) * (6 * (a : Int) * (b : Int) + 15 * (L : Int) + (L : Int) - 1 + 3 * (d : Int)) := by
      grind
    have hmul : (3 * (L : Int) + 6) * (80 * (L : Int) * (L : Int)) ≤
        (3 * (L : Int) + 6) * (441 * (a : Int) * (b : Int)) :=
      Int.mul_le_mul_of_nonneg_left hab441 (by omega)
    have hpoly : (0 : Int) ≤ (3 * (L : Int) + 6) * (80 * (L : Int) * (L : Int)) -
        441 * (52 * (L : Int) * (L : Int) - 17 * (L : Int) + 1) := by
      have h1 : (0 : Int) ≤ (240 * (L : Int) - 22452) * (L : Int) * (L : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      have hid3 : (3 * (L : Int) + 6) * (80 * (L : Int) * (L : Int)) -
          441 * (52 * (L : Int) * (L : Int) - 17 * (L : Int) + 1) =
          (240 * (L : Int) - 22452) * (L : Int) * (L : Int) + 7497 * (L : Int) - 441 := by grind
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
  · -- E * E ≤ r * d, scaled by 9 with s = 3 * d ∈ [36, L - 1]
    have hQ : (0 : Int) ≤
        (3 * (a : Int) * (b : Int) - 9 * (L : Int)) * (3 * (d : Int)) -
        (2 : Int) * (3 * (d : Int)) * (3 * (d : Int)) -
        9 * (L : Int) * (L : Int) := by
      apply quad_concave_nonneg (d1 := 36) (d2 := (L : Int) - 1)
      · omega
      · omega
      · omega
      · -- At s1 = 36: 441 * Q(36) ≥ 4671*L^2 - 142884*L - 1143072 > 0 for L ≥ 130
        have h1 : (0 : Int) ≤ (4671 * (L : Int) - 142884) * (L : Int) - 1143072 := by
          have ha1 : 130 * (4671 * 130 - 142884) ≤ (L : Int) * (4671 * (L : Int) - 142884) := by
            have hid : (L : Int) * (4671 * (L : Int) - 142884) - 130 * (4671 * 130 - 142884) =
                ((L : Int) - 130) * (4671 * (L : Int) + 464346) := by grind
            have hnn : (0 : Int) ≤ ((L : Int) - 130) * (4671 * (L : Int) + 464346) :=
              Int.mul_nonneg (by omega) (by omega)
            omega
          grind
        have hid : 441 * ((3 * (a : Int) * (b : Int) - 9 * (L : Int)) * 36 - 2 * 36 * 36 - 9 * (L : Int) * (L : Int)) =
            108 * (441 * (a : Int) * (b : Int) - 80 * (L : Int) * (L : Int)) +
            ((4671 * (L : Int) - 142884) * (L : Int) - 1143072) := by grind
        omega
      · -- At s2 = L - 1: 441 * Q(L - 1) ≥ (240*L - 9060)*L^2 + 5733*L - 882 > 0 for L ≥ 130
        have hmul : 3 * ((L : Int) - 1) * (80 * (L : Int) * (L : Int)) ≤
            3 * ((L : Int) - 1) * (441 * (a : Int) * (b : Int)) :=
          Int.mul_le_mul_of_nonneg_left hab441 (by omega)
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

/-- Core `Cond28` verification for `k = 4` (which only occurs when `2 * a < b` and
    `2 * d ≤ b - 2 * a + 6`) on `100 ≤ b`, `5 * b ≤ 16 * a`, `3 * d < L`, `E < d^2`. -/
theorem cond28_k4 {a b E r d L : Nat}
    (hab : a ≤ b) (hb : 100 ≤ b) (h516 : 5 * b ≤ 16 * a)
    (h2ab : 2 * a < b) (h2d : 2 * d ≤ b - 2 * a + 6)
    (hl : L + 2 = a + b) (heq : E = L + d) (hvol : r + E = a * b)
    (h3d : 3 * d < L) (hsq : E < d * d) :
    Cond28 b E r d 4 := by
  have hd12 : 12 ≤ d := by
    by_cases h : d ≤ 11
    · have : d * d ≤ 11 * 11 := Nat.mul_le_mul h h; omega
    · omega
  have hlZ : (L : Int) + 2 = (a : Int) + (b : Int) := by omega
  have heqZ : (E : Int) = (L : Int) + (d : Int) := by omega
  have hvolZ : (r : Int) + (E : Int) = (a : Int) * (b : Int) := by
    have : ((r + E : Nat) : Int) = ((a * b : Nat) : Int) := by exact congrArg Int.ofNat hvol
    simpa [Int.natCast_add, Int.natCast_mul] using this
  have hL130 : (130 : Int) ≤ (L : Int) := by omega
  have h4d : 4 * d < E := by omega
  let u : Int := 16 * (a : Int) - 5 * (b : Int)
  let v : Int := (b : Int) - 2 * (a : Int)
  have hu : 0 ≤ u := by omega
  have hv18 : 18 ≤ v := by omega
  have huv : 300 ≤ u + 8 * v := by omega
  refine ⟨by omega, h4d, ?_, ?_, ?_⟩
  · -- 4 * E * E ≤ b * d * (E - 4 * d), scaled by 4 with s = 2 * d ∈ [24, b - 2*a + 6]
    have hQ : (0 : Int) ≤
        ((2 * (b : Int) - 16) * (L : Int)) * (2 * (d : Int)) -
        (3 * (b : Int) + 4) * (2 * (d : Int)) * (2 * (d : Int)) -
        16 * (L : Int) * (L : Int) := by
      apply quad_concave_nonneg (d1 := 24) (d2 := (b : Int) - 2 * (a : Int) + 6)
      · omega
      · omega
      · omega
      · -- At s1 = 24: 3*b ≥ 2*L + 5 and L ≥ 130
        have hbL : 2 * (L : Int) + 5 ≤ 3 * (b : Int) := by omega
        have hc : (0 : Int) ≤ 48 * (L : Int) - 1728 := by omega
        have hmul : (48 * (L : Int) - 1728) * (2 * (L : Int) + 5) ≤
            (48 * (L : Int) - 1728) * (3 * (b : Int)) := Int.mul_le_mul_of_nonneg_left hbL hc
        have hpoly : (0 : Int) ≤ 48 * (L : Int) * (L : Int) - 4368 * (L : Int) - 15552 := by
          have ha1 : 130 * (48 * 130 - 4368) ≤ (L : Int) * (48 * (L : Int) - 4368) := by
            have hid : (L : Int) * (48 * (L : Int) - 4368) - 130 * (48 * 130 - 4368) =
                ((L : Int) - 130) * (48 * (L : Int) + 1872) := by grind
            have hnn : (0 : Int) ≤ ((L : Int) - 130) * (48 * (L : Int) + 1872) :=
              Int.mul_nonneg (by omega) (by omega)
            omega
          grind
        have hrel : 3 * (((2 * (b : Int) - 16) * (L : Int)) * 24 - (3 * (b : Int) + 4) * 24 * 24 - 16 * (L : Int) * (L : Int)) -
            ((48 * (L : Int) - 1728) * (3 * (b : Int)) - (48 * (L : Int) - 1728) * (2 * (L : Int) + 5)) =
            48 * (L : Int) * (L : Int) - 4368 * (L : Int) - 15552 := by grind
        omega
      · -- At s2 = v + 6: 108 * Q4_1(s2) expressed in (u, v)
        have h108 : 108 * (((2 * (b : Int) - 16) * (L : Int)) * ((b : Int) - 2 * (a : Int) + 6) -
            (3 * (b : Int) + 4) * ((b : Int) - 2 * (a : Int) + 6) * ((b : Int) - 2 * (a : Int) + 6) -
            16 * (L : Int) * (L : Int)) =
            (36 * v - 216) * u * u + (432 * v * v - 5112 * v - 6480) * u +
            (1152 * v * v * v - 27072 * v * v - 51840 * v - 1728) := by
          dsimp only [u, v]; grind
        have hc1 : 41472 ≤ 432 * v * v - 5112 * v - 6480 := by
          have : 432 * v * v - 5112 * v - 6480 - 41472 = (v - 18) * (432 * v + 2664) := by grind
          have hnn : 0 ≤ (v - 18) * (432 * v + 2664) := Int.mul_nonneg (by omega) (by omega)
          omega
        by_cases hv26 : 26 ≤ v
        · have ht1 : 0 ≤ (36 * v - 216) * u * u :=
            Int.mul_nonneg (Int.mul_nonneg (by omega) hu) hu
          have ht2 : 0 ≤ (432 * v * v - 5112 * v - 6480) * u :=
            Int.mul_nonneg (by omega) hu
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
        · -- 18 ≤ v ≤ 25, so u ≥ 300 - 8*v ≥ 100
          have hu100 : 100 ≤ u := by omega
          have hu2 : 10000 ≤ u * u := Int.mul_le_mul hu100 hu100 (by omega) (by omega)
          have ht1 : 4320000 ≤ (36 * v - 216) * u * u := by
            have h := Int.mul_le_mul (by omega : 432 ≤ 36 * v - 216) hu2 (by omega) (by omega)
            have : (36 * v - 216) * u * u = (36 * v - 216) * (u * u) := by grind
            omega
          have ht2 : 4147200 ≤ (432 * v * v - 5112 * v - 6480) * u :=
            Int.mul_le_mul hc1 hu100 (by omega) (by omega)
          have hv2 : v * v ≤ 625 := Int.mul_le_mul (by omega : v ≤ 25) (by omega : v ≤ 25) (by omega) (by omega)
          have hv3 : 18 * (v * v) ≤ v * v * v := by
            have : v * v * v - 18 * (v * v) = (v - 18) * (v * v) := by grind
            have hnn : 0 ≤ (v - 18) * (v * v) :=
              Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
            omega
          have hlin : 1152 * v * v * v - 27072 * v * v = 1152 * (v * v * v) - 27072 * (v * v) := by grind
          omega
    have hid : 4 * ((b : Int) * (d : Int) * ((E : Int) - 4 * (d : Int)) - 4 * (E : Int) * (E : Int)) =
        ((2 * (b : Int) - 16) * (L : Int)) * (2 * (d : Int)) -
        (3 * (b : Int) + 4) * (2 * (d : Int)) * (2 * (d : Int)) -
        16 * (L : Int) * (L : Int) := by grind
    have hZ : (4 : Int) * (E : Int) * (E : Int) ≤ (b : Int) * (d : Int) * ((E : Int) - 4 * (d : Int)) := by omega
    have hsub : ((E - 4 * d : Nat) : Int) = (E : Int) - 4 * (d : Int) := by omega
    have hN : ((4 * E * E : Nat) : Int) ≤ ((b * d * (E - 4 * d) : Nat) : Int) := by
      simp only [Int.natCast_mul]; rw [hsub]; exact hZ
    exact Int.ofNat_le.mp hN
  · -- 4 * E * E ≤ r * (E - 4 * d): strictly decreasing in s = 2*d, check at s2 = v + 6!
    have hsle : 2 * (d : Int) ≤ v + 6 := by omega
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
    have hc1 : 148608 ≤ 1104 * v * v - 11640 * v + 432 := by
      have : 1104 * v * v - 11640 * v + 432 - 148608 = (v - 18) * (1104 * v + 8232) := by grind
      have hnn : 0 ≤ (v - 18) * (1104 * v + 8232) := Int.mul_nonneg (by omega) (by omega)
      omega
    have h108_nn : 0 ≤ 12 * u * u * u + (204 * v - 804) * u * u + (1104 * v * v - 11640 * v + 432) * u +
        (1920 * v * v * v - 41664 * v * v + 4320 * v + 3024) := by
      by_cases hv26 : 26 ≤ v
      · have ht1 : 0 ≤ (204 * v - 804) * u * u :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) hu) hu
        have ht2 : 0 ≤ (1104 * v * v - 11640 * v + 432) * u :=
          Int.mul_nonneg (by omega) hu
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
      · have hu100 : 100 ≤ u := by omega
        have hu2 : 10000 ≤ u * u := Int.mul_le_mul hu100 hu100 (by omega) (by omega)
        have ht1 : 28680000 ≤ (204 * v - 804) * u * u := by
          have h := Int.mul_le_mul (by omega : 2868 ≤ 204 * v - 804) hu2 (by omega) (by omega)
          have : (204 * v - 804) * u * u = (204 * v - 804) * (u * u) := by grind
          omega
        have ht2 : 0 ≤ (1104 * v * v - 11640 * v + 432) * u :=
          Int.mul_nonneg (by omega) hu
        have hv2 : v * v ≤ 625 := Int.mul_le_mul (by omega : v ≤ 25) (by omega : v ≤ 25) (by omega) (by omega)
        have hv3 : 18 * (v * v) ≤ v * v * v := by
          have : v * v * v - 18 * (v * v) = (v - 18) * (v * v) := by grind
          have hnn : 0 ≤ (v - 18) * (v * v) :=
            Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
          omega
        have hlin : 1920 * v * v * v - 41664 * v * v = 1920 * (v * v * v) - 41664 * (v * v) := by grind
        omega
    have hZ : (4 : Int) * (E : Int) * (E : Int) ≤ (r : Int) * ((E : Int) - 4 * (d : Int)) := by omega
    have hsub : ((E - 4 * d : Nat) : Int) = (E : Int) - 4 * (d : Int) := by omega
    have hN : ((4 * E * E : Nat) : Int) ≤ ((r * (E - 4 * d) : Nat) : Int) := by
      simp only [Int.natCast_mul]; rw [hsub]; exact hZ
    exact Int.ofNat_le.mp hN
  · -- E * E ≤ r * d (already holds by cond28_k3!)
    exact (cond28_k3 hab hb h516 hl heq hvol h3d hsq).2.2.2.2

/-- **Part A Master Theorem**: For ALL `12 ≤ a ≤ b`, `100 ≤ b ≤ 500`, `5 * b ≤ 16 * a`,
    `L + 2 = a + b`, `E = L + d`, `r + E = a * b`, `3 * d < L`, `E < d * d`,
    both `2 ≤ d ≤ b - 2` and `Cond28 b E r d (K74 a b E d)` hold unconditionally! -/
theorem cond28_of_5b_le_16a {a b E r d L : Nat}
    (ha : 12 ≤ a) (hab : a ≤ b) (hb : 100 ≤ b) (hb500 : b ≤ 500) (h516 : 5 * b ≤ 16 * a)
    (hl : L + 2 = a + b) (heq : E = L + d) (hvol : r + E = a * b)
    (h3d : 3 * d < L) (hsq : E < d * d) :
    2 ≤ d ∧ d ≤ b - 2 ∧ Cond28 b E r d (K74 a b E d) := by
  have hd12 : 12 ≤ d := by
    by_cases h : d ≤ 11
    · have : d * d ≤ 11 * 11 := Nat.mul_le_mul h h; omega
    · omega
  have hdb : d ≤ b - 2 := by omega
  obtain ⟨hk1, hk4⟩ := k74_le_4_of_5b_le_16a ha hab hb hb500 h516 hl heq h3d hsq
  by_cases hk3 : K74 a b E d ≤ 3
  · exact ⟨by omega, hdb, cond28_of_le_k hk1 hk3 (cond28_k3 hab hb h516 hl heq hvol h3d hsq)⟩
  · have hk4eq : K74 a b E d = 4 := by omega
    have hHlt : 3 * min (d + a - 3) (b - 1) < E := by
      by_cases hle : E ≤ 3 * min (d + a - 3) (b - 1)
      · have := ceilDiv_le_iff_le_mul (by omega : 0 < min (d + a - 3) (b - 1)) hle
        change K74 a b E d ≤ 3 at this
        omega
      · omega
    have h2ab : 2 * a < b := by
      by_cases h : b ≤ 2 * a
      · have := (k74_le_3_of_b_le_2a ha hab hb h hl heq h3d hsq).2
        omega
      · omega
    have h2d : 2 * d ≤ b - 2 * a + 6 := by
      have hmin : d + a - 3 ≤ b - 1 := by
        by_cases h : b - 1 < d + a - 3
        · rw [Nat.min_eq_right (by omega)] at hHlt; omega
        · omega
      rw [Nat.min_eq_left hmin] at hHlt
      omega
    rw [hk4eq]
    exact ⟨by omega, hdb, cond28_k4 hab hb h516 h2ab h2d hl heq hvol h3d hsq⟩

/-! ### 3. Part B: `16 * a < 5 * b` and `100 ≤ b` → `Corr715` -/

/-- **Part B Master Theorem**: For ALL `12 ≤ a`, `16 * a < 5 * b`, `100 ≤ b` (no upper bound on `b`!),
    `L + 2 = a + b`, `E = L + d`, `r + E = a * b`, `3 * d < L`, `E < d * d`, `Bounds986 a b d L`,
    proves `Corr715 a b E r d L` (already eliminated in `after1329 S` via `¬ready1241`). -/
theorem corr715_of_16a_lt_5b {a b E r d L : Nat}
    (ha : 12 ≤ a) (hb : 100 ≤ b) (h516 : 16 * a < 5 * b)
    (hl : L + 2 = a + b) (heq : E = L + d) (hvol : r + E = a * b)
    (h3d : 3 * d < L) (hsq : E < d * d) (hb986 : Bounds986 a b d L) :
    Corr715 a b E r d L := by
  have hd11 : 11 ≤ d := by
    by_cases h : d ≤ 10
    · have : d * d ≤ 10 * 10 := Nat.mul_le_mul h h
      omega
    · omega
  have h4E_r : 4 * E ≤ r := by
    have hab : 12 * b ≤ a * b := Nat.mul_le_mul_right b ha
    omega
  have hrE : 0 < r - E := by omega
  have hdL : 0 < d * L := Nat.mul_pos (by omega) (by omega)
  have hdrE : 0 < d * (r - E) := Nat.mul_pos (by omega) hrE
  dsimp only [Corr715]
  let k1 := ceilDiv (E * E) (d * L)
  let k2 := ceilDiv (E * r) (d * (r - E))
  let k := K715 E r d L
  let t := ceilDiv k (a - 2)
  have hk1_lt : 3 * (k1 * d) < 4 * L + 7 * d := by
    have b1 : k1 * (d * L) < E * E + d * L := ceilDiv_mul_lt hdL
    by_cases h : 4 * L + 7 * d ≤ 3 * (k1 * d)
    · have hmul : (4 * L + 7 * d) * L ≤ 3 * (k1 * d) * L := Nat.mul_le_mul_right L h
      have h3 : 3 * (k1 * d) * L = 3 * (k1 * (d * L)) := by
        rw [Nat.mul_assoc 3, Nat.mul_assoc k1]
      have h3dL : 3 * (d * d) < d * L := by
        have hlt : 3 * d * d < L * d := Nat.mul_lt_mul_of_pos_right h3d (by omega)
        have h1 : 3 * (d * d) = 3 * d * d := (Nat.mul_assoc 3 d d).symm
        have h2 : d * L = L * d := Nat.mul_comm d L
        omega
      have hLL : 3 * (E * E + d * L) ≤ (4 * L + 7 * d) * L := by
        have hEsq : E * E = L * L + 2 * (d * L) + d * d := by
          rw [heq]; grind
        have hRHS : (4 * L + 7 * d) * L = 4 * (L * L) + 7 * (d * L) := by grind
        have h3dL' : 3 * (d * d) ≤ d * L := Nat.le_of_lt h3dL
        have h3dLL : 3 * (d * L) < L * L := by
          have hlt : 3 * d * L < L * L := Nat.mul_lt_mul_of_pos_right h3d (by omega)
          have h1 : 3 * (d * L) = 3 * d * L := (Nat.mul_assoc 3 d L).symm
          omega
        omega
      omega
    · omega
  have hk2_lt : 3 * (k2 * d) < 4 * L + 7 * d := by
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
        rw [h1, h2]
        exact Nat.mul_le_mul_left E h3r
      have hRHS : (4 * L + 7 * d) * (r - E) = 4 * E * (r - E) + 3 * (d * (r - E)) := by
        rw [heq]; grind
      omega
    · omega
  have hk_lt : 3 * (k * d) < 4 * L + 7 * d := by
    have hkeq : k = max k1 k2 := rfl
    rw [hkeq]
    by_cases h : k1 ≤ k2
    · rw [Nat.max_eq_right h]; exact hk2_lt
    · rw [Nat.max_eq_left (by omega)]; exact hk1_lt
  have ht_lt : t * (a - 2) < k + (a - 2) := ceilDiv_mul_lt (by omega : 0 < a - 2)
  have htd_lt : 3 * (a - 2) * (t * d) < 4 * L + 7 * d + 3 * (a - 2) * d := by
    have hmul : t * (a - 2) * d < (k + (a - 2)) * d :=
      Nat.mul_lt_mul_of_pos_right ht_lt (by omega)
    have h1 : 3 * (a - 2) * (t * d) = 3 * (t * (a - 2) * d) := by grind
    have h2 : 3 * ((k + (a - 2)) * d) = 3 * (k * d) + 3 * (a - 2) * d := by grind
    omega
  have hmul_k : ∀ c : Nat, c ≤ d → (3 * c) * k ≤ 3 * (k * d) := by
    intro c hc
    have h1 : k * c ≤ k * d := Nat.mul_le_mul_left k hc
    have h2 : (3 * c) * k = 3 * (k * c) := by grind
    omega
  change d ≤ L ∧ 2 * E ≤ r ∧ t * (d + (a - 2)) ≤ b - k ∧ d + (a - 2) + t * d ≤ b - k
  refine ⟨by omega, by omega, ?_, ?_⟩
  · -- t * (d + (a - 2)) ≤ b - k, i.e. t * d + t * (a - 2) + k ≤ b
    have hdist : t * (d + (a - 2)) = t * d + t * (a - 2) := Nat.mul_add t d (a - 2)
    by_cases ha14 : a ≤ 14
    · have h30td : 30 * (t * d) < 4 * L + 37 * d := by
        have h1 : 3 * (a - 2) * (t * d - d) < 4 * L + 7 * d := by
          rw [Nat.mul_sub_left_distrib]; omega
        have h2 : 30 * (t * d - d) ≤ 3 * (a - 2) * (t * d - d) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      by_cases hd17 : d ≤ 17
      · have h33k : 33 * k < 4 * L + 7 * d := by
          have := hmul_k 11 hd11; omega
        have hE289 : E < 289 := by
          have : d * d ≤ 17 * 17 := Nat.mul_le_mul hd17 hd17; omega
        omega
      · have h54k : 54 * k < 4 * L + 7 * d := by
          have := hmul_k 18 (by omega); omega
        omega
    · have h5d : 5 * d < L := hb986 7 (by omega) (by omega) (by omega)
      have h39td : 39 * (t * d) < 4 * L + 46 * d := by
        have h1 : 3 * (a - 2) * (t * d - d) < 4 * L + 7 * d := by
          rw [Nat.mul_sub_left_distrib]; omega
        have h2 : 39 * (t * d - d) ≤ 3 * (a - 2) * (t * d - d) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      by_cases hd16 : d ≤ 16
      · have h33k : 33 * k < 4 * L + 7 * d := by
          have := hmul_k 11 hd11; omega
        have hE256 : E < 256 := by
          have : d * d ≤ 16 * 16 := Nat.mul_le_mul hd16 hd16; omega
        by_cases hk_le : k ≤ a - 2
        · have ht1 : t ≤ 1 := ceilDiv_le_iff_le_mul (by omega : 0 < a - 2) (by omega)
          have : t * (d + (a - 2)) ≤ d + (a - 2) := by
            have := Nat.mul_le_mul_right (d + (a - 2)) ht1; simpa using this
          omega
        · omega
      · have h51k : 51 * k < 4 * L + 7 * d := by
          have := hmul_k 17 (by omega); omega
        by_cases hk_le : k ≤ a - 2
        · have ht1 : t ≤ 1 := ceilDiv_le_iff_le_mul (by omega : 0 < a - 2) (by omega)
          have : t * (d + (a - 2)) ≤ d + (a - 2) := by
            have := Nat.mul_le_mul_right (d + (a - 2)) ht1; simpa using this
          omega
        · omega
  · -- (d + (a - 2)) + t * d ≤ b - k
    by_cases ha14 : a ≤ 14
    · have h30td : 30 * (t * d) < 4 * L + 37 * d := by
        have h1 : 3 * (a - 2) * (t * d - d) < 4 * L + 7 * d := by
          rw [Nat.mul_sub_left_distrib]; omega
        have h2 : 30 * (t * d - d) ≤ 3 * (a - 2) * (t * d - d) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      by_cases hd17 : d ≤ 17
      · have h33k : 33 * k < 4 * L + 7 * d := by
          have := hmul_k 11 hd11; omega
        omega
      · have h54k : 54 * k < 4 * L + 7 * d := by
          have := hmul_k 18 (by omega); omega
        by_cases hk_le : k ≤ a - 2
        · have ht1 : t ≤ 1 := ceilDiv_le_iff_le_mul (by omega : 0 < a - 2) (by omega)
          have : t * d ≤ d := by
            have := Nat.mul_le_mul_right d ht1; simpa using this
          omega
        · have h33d : 33 * d ≤ 3 * (k * d) := by
            have h1 : 11 * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
            omega
          omega
    · have h5d : 5 * d < L := hb986 7 (by omega) (by omega) (by omega)
      have h39td : 39 * (t * d) < 4 * L + 46 * d := by
        have h1 : 3 * (a - 2) * (t * d - d) < 4 * L + 7 * d := by
          rw [Nat.mul_sub_left_distrib]; omega
        have h2 : 39 * (t * d - d) ≤ 3 * (a - 2) * (t * d - d) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      by_cases hd16 : d ≤ 16
      · have h33k : 33 * k < 4 * L + 7 * d := by
          have := hmul_k 11 hd11; omega
        omega
      · have h51k : 51 * k < 4 * L + 7 * d := by
          have := hmul_k 17 (by omega); omega
        by_cases hk_le : k ≤ a - 2
        · have ht1 : t ≤ 1 := ceilDiv_le_iff_le_mul (by omega : 0 < a - 2) (by omega)
          have : t * d ≤ d := by
            have := Nat.mul_le_mul_right d ht1; simpa using this
          omega
        · have h42d : 42 * d ≤ 3 * (k * d) := by
            have h1 : 14 * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
            omega
          omega

/-- **Combined Stage 17 Core Theorem for `b ≤ 500` (`a ≥ 12, 100 ≤ b ≤ 500`)**:
    Every `(a, b, c)` with `12 ≤ a ≤ b` and `100 ≤ b ≤ 500` satisfying the scope
    invariants (`3 * d < L`, `E < d^2`, `Bounds986`) satisfies EITHER `Corr715`
    (contradicting `¬ready1241` in `after1329 S`) OR `2 ≤ d ≤ b - 2 ∧ Cond28 b E r d (K74 a b E d)`
    (closing via `GeminiF2Core.cor75_of_cond28` + `Thm74Bridge`). -/
theorem small_b_a12_ge_100 {a b E r d L : Nat}
    (ha : 12 ≤ a) (hab : a ≤ b) (hb : 100 ≤ b) (hb500 : b ≤ 500)
    (hl : L + 2 = a + b) (heq : E = L + d) (hvol : r + E = a * b)
    (h3d : 3 * d < L) (hsq : E < d * d) (hb986 : Bounds986 a b d L) :
    Corr715 a b E r d L ∨ (2 ≤ d ∧ d ≤ b - 2 ∧ Cond28 b E r d (K74 a b E d)) := by
  by_cases h516 : 5 * b ≤ 16 * a
  · exact Or.inr (cond28_of_5b_le_16a ha hab hb hb500 h516 hl heq hvol h3d hsq)
  · exact Or.inl (corr715_of_16a_lt_5b ha hb (by omega) hl heq hvol h3d hsq hb986)

#print axioms quad_concave_nonneg
#print axioms ab_lower_441
#print axioms cond28_of_5b_le_16a
#print axioms corr715_of_16a_lt_5b
#print axioms small_b_a12_ge_100

end RectangularH3.GeminiU2.SmallBCore
