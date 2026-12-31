import DuetU2.SmallPos
import DuetU2.Large85B

/-!
# 第8.40節：傾きを三乗根に近づける族（P < 2l）

* 傾き `s_h(ε) = τ_h - ε/(3λ_h) + ε² h`（`τ_h = θ_h²`、`θ_h³ = 1`）。`s_h³ - 1 = ε Q_h`、`Q_h(0) = -τ_h²/λ_h`。
* 係数 `c_a`：指数 `a = o + 2 + q`（`q ≤ K - o`）に `ε^{E(q)} e_q`、`E(q) = d + 1 - #{番号付き ≤ q}`。
* 番号付きの位置 `q` の差商列の第二因子 (71) `F = (s³-1)c_a + s²c_{a-1} + s c_{a-2} + c_{a-3}` は
  `ε^{E(q-1)} F'` と割れ（`FP_eq`）、`F'(0)` は `-τ²/λ e_q + τ² e_{q-1} + [q-1 は番号なし] τ e_{q-2}`（`FPp_eval0`）。
* 通常列 `Y_h = Σ_ν c_ν P_ν(s_h)` を `ε` の多項式として書く（基本点の積 `H_0` も `ε` の多項式）。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial

variable {P : ℕ}

/-- 傾きの多項式。 -/
noncomputable def sP (θ lam : Fin P → ℂ) (h : Fin P) : ℂ[X] :=
  C (θ h ^ 2) - X * C ((3 * lam h)⁻¹) + X ^ 2 * C ((h : ℕ) : ℂ)

/-- `s = τ + ε r`。 -/
noncomputable def rP (lam : Fin P → ℂ) (h : Fin P) : ℂ[X] :=
  -C ((3 * lam h)⁻¹) + X * C ((h : ℕ) : ℂ)

/-- `s³ - 1 = ε Q`。 -/
noncomputable def QP (θ lam : Fin P → ℂ) (h : Fin P) : ℂ[X] :=
  3 * C (θ h ^ 4) * rP lam h + 3 * C (θ h ^ 2) * X * rP lam h ^ 2 + X ^ 2 * rP lam h ^ 3

variable {θ lam : Fin P → ℂ}

theorem sP_eq (h : Fin P) : sP θ lam h = C (θ h ^ 2) + X * rP lam h := by
  simp only [sP, rP]; ring

theorem sP_cube (hθ : ∀ h, θ h ^ 3 = 1) (h : Fin P) :
    sP θ lam h ^ 3 - 1 = X * QP θ lam h := by
  have h6 : C (θ h ^ 2) ^ 3 = 1 := by
    rw [← C_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hθ h, one_pow, C_1]
  rw [sP_eq, QP]
  have e4 : C (θ h ^ 4) = C (θ h ^ 2) ^ 2 := by rw [← C_pow, ← pow_mul]
  rw [e4]
  linear_combination h6

theorem sP_eval0 (h : Fin P) : (sP θ lam h).eval 0 = θ h ^ 2 := by simp [sP]

theorem QP_eval0 (hlam : ∀ h, lam h ≠ 0) (h : Fin P) :
    (QP θ lam h).eval 0 = -(θ h ^ 4) / lam h := by
  simp only [QP, rP, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_neg, eval_ofNat]
  field_simp [hlam h]
  ring

theorem sP_injective (h h' : Fin P) (hne : h ≠ h') : sP θ lam h ≠ sP θ lam h' := by
  intro he
  have := congrArg (fun f => f.coeff 2) he
  simp only [sP, coeff_add, coeff_sub, coeff_C, coeff_X_mul, coeff_X_pow_mul'] at this
  simp at this
  exact hne (Fin.ext (by exact_mod_cast this))

/-! ### 係数と第二因子 -/

variable (b : ℕ → ℕ) (S o : ℕ)

/-- 指数を持つ最後の位置 `K - o`。 -/
def Qm : ℕ := startP b S + b S + 2 - o

/-- ε の冪 `E(q) = d + 1 - cnt(q)`、`d = cnt(K - o)`。 -/
noncomputable def Ee (q : ℕ) : ℕ := cntP b S (Qm b S o) + 1 - cntP b S q

/-- 指数 `a` の係数ベクトル。 -/
noncomputable def cP {K : ℕ} (a : ℕ) : Fin K → ℂ[X] :=
  fun r => if o + 2 ≤ a ∧ a - (o + 2) ≤ Qm b S o ∧ (r : ℕ) = a - (o + 2) then
    X ^ Ee b S o (a - (o + 2)) else 0

/-- 第二因子 (71)。 -/
noncomputable def FP {K : ℕ} (q : ℕ) (h : Fin P) : Fin K → ℂ[X] :=
  fun r => (sP θ lam h ^ 3 - 1) * cP b S o (o + 2 + q) r + sP θ lam h ^ 2 * cP b S o (o + 2 + q - 1) r +
    sP θ lam h * cP b S o (o + 2 + q - 2) r + cP b S o (o + 2 + q - 3) r

/-- `ε^{E(q-1)}` で割った第二因子。 -/
noncomputable def FPp {K : ℕ} (q : ℕ) (h : Fin P) : Fin K → ℂ[X] :=
  fun r => (if (r : ℕ) = q then QP θ lam h else 0) + (if (r : ℕ) + 1 = q then sP θ lam h ^ 2 else 0) +
    (if (r : ℕ) + 2 = q then sP θ lam h * X ^ (Ee b S o (q - 2) - Ee b S o (q - 1)) else 0) +
    (if (r : ℕ) + 3 = q then X ^ (Ee b S o (q - 3) - Ee b S o (q - 1)) else 0)

variable {b S o}

theorem cP_eq {K : ℕ} {q : ℕ} (hq : q ≤ Qm b S o) (r : Fin K) :
    cP (K := K) b S o (o + 2 + q) r = if (r : ℕ) = q then X ^ Ee b S o q else 0 := by
  simp only [cP, show o + 2 ≤ o + 2 + q by omega, show o + 2 + q - (o + 2) = q by omega, hq, true_and]

theorem cP_low {K : ℕ} {a : ℕ} (ha : a < o + 2) (r : Fin K) : cP (K := K) b S o a r = 0 := by
  simp only [cP]; rw [if_neg (by omega)]

theorem Ee_ge_one {q : ℕ} (hq : q ≤ Qm b S o) : 1 ≤ Ee b S o q := by
  have := cntP_mono (b := b) (S := S) hq
  unfold Ee; omega

theorem Ee_mono {q q' : ℕ} (h : q ≤ q') : Ee b S o q' ≤ Ee b S o q := by
  have := cntP_mono (b := b) (S := S) h
  unfold Ee; omega

theorem Ee_num {q : ℕ} (hq : isNum b S q) (hqQ : q ≤ Qm b S o) (hq1 : 1 ≤ q) :
    Ee b S o q + 1 = Ee b S o (q - 1) := by
  have hs := cntP_succ (b := b) (S := S) (q - 1)
  rw [show q - 1 + 1 = q by omega, if_pos hq] at hs
  have := cntP_mono (b := b) (S := S) hqQ
  unfold Ee; omega

theorem num_pos {q : ℕ} (hq : isNum b S q) : 1 ≤ q := by
  obtain ⟨i, -, h1, -⟩ := hq; omega

/-- **第二因子の割り算。** -/
theorem FP_eq {K : ℕ} {q : ℕ} (hq : isNum b S q) (hqQ : q ≤ Qm b S o) (hθ : ∀ h, θ h ^ 3 = 1)
    (h : Fin P) (r : Fin K) :
    FP (θ := θ) (lam := lam) b S o q h r = X ^ Ee b S o (q - 1) * FPp (θ := θ) (lam := lam) b S o q h r := by
  have hq1 := num_pos hq
  have hE := Ee_num hq hqQ hq1
  have e1 : o + 2 + q - 1 = o + 2 + (q - 1) := by omega
  simp only [FP, FPp]
  rw [cP_eq hqQ, e1, cP_eq (by omega), sP_cube hθ]
  by_cases hq2 : 2 ≤ q
  · rw [show o + 2 + q - 2 = o + 2 + (q - 2) by omega, cP_eq (by omega)]
    by_cases hq3 : 3 ≤ q
    · rw [show o + 2 + q - 3 = o + 2 + (q - 3) by omega, cP_eq (by omega)]
      have m2 := Ee_mono (b := b) (S := S) (o := o) (show q - 2 ≤ q - 1 by omega)
      have m3 := Ee_mono (b := b) (S := S) (o := o) (show q - 3 ≤ q - 1 by omega)
      by_cases r0 : (r : ℕ) = q
      · simp only [r0, if_true, show ¬ q + 1 = q by omega, show ¬ q = q - 1 by omega,
          show ¬ q = q - 2 by omega, show ¬ q = q - 3 by omega, show ¬ q + 2 = q by omega,
          show ¬ q + 3 = q by omega, if_false]
        rw [← hE]; ring
      by_cases r1 : (r : ℕ) + 1 = q
      · have : (r : ℕ) = q - 1 := by omega
        simp only [this, if_true, show ¬ q - 1 = q by omega, show ¬ q - 1 = q - 2 by omega,
          show ¬ q - 1 = q - 3 by omega, show q - 1 + 1 = q by omega,
          show ¬ q - 1 + 2 = q by omega, show ¬ q - 1 + 3 = q by omega, if_false]
        ring
      by_cases r2 : (r : ℕ) + 2 = q
      · have : (r : ℕ) = q - 2 := by omega
        simp only [this, if_true, show ¬ q - 2 = q by omega, show ¬ q - 2 = q - 1 by omega,
          show ¬ q - 2 = q - 3 by omega, show ¬ q - 2 + 1 = q by omega,
          show q - 2 + 2 = q by omega, show ¬ q - 2 + 3 = q by omega, if_false]
        obtain ⟨t, ht⟩ : ∃ t, Ee b S o (q - 2) = Ee b S o (q - 1) + t := ⟨_, (Nat.add_sub_cancel' m2).symm⟩
        rw [ht, Nat.add_sub_cancel_left, pow_add]; ring
      by_cases r3 : (r : ℕ) + 3 = q
      · have : (r : ℕ) = q - 3 := by omega
        simp only [this, if_true, show ¬ q - 3 = q by omega, show ¬ q - 3 = q - 1 by omega,
          show ¬ q - 3 = q - 2 by omega, show ¬ q - 3 + 1 = q by omega,
          show ¬ q - 3 + 2 = q by omega, show q - 3 + 3 = q by omega, if_false]
        obtain ⟨t, ht⟩ : ∃ t, Ee b S o (q - 3) = Ee b S o (q - 1) + t := ⟨_, (Nat.add_sub_cancel' m3).symm⟩
        rw [ht, Nat.add_sub_cancel_left, pow_add]; ring
      simp only [r0, r1, r2, r3, show ¬ (r : ℕ) = q - 1 by omega, show ¬ (r : ℕ) = q - 2 by omega,
        show ¬ (r : ℕ) = q - 3 by omega, if_false]
      ring
    · rw [cP_low (by omega)]
      have m2 := Ee_mono (b := b) (S := S) (o := o) (show q - 2 ≤ q - 1 by omega)
      by_cases r0 : (r : ℕ) = q
      · simp only [r0, if_true, show ¬ q + 1 = q by omega, show ¬ q = q - 1 by omega,
          show ¬ q = q - 2 by omega, show ¬ q + 2 = q by omega, show ¬ q + 3 = q by omega, if_false]
        rw [← hE]; ring
      by_cases r1 : (r : ℕ) + 1 = q
      · have : (r : ℕ) = q - 1 := by omega
        simp only [this, if_true, show ¬ q - 1 = q by omega, show ¬ q - 1 = q - 2 by omega,
          show q - 1 + 1 = q by omega, show ¬ q - 1 + 2 = q by omega, show ¬ q - 1 + 3 = q by omega,
          if_false]
        ring
      by_cases r2 : (r : ℕ) + 2 = q
      · have : (r : ℕ) = q - 2 := by omega
        simp only [this, if_true, show ¬ q - 2 = q by omega, show ¬ q - 2 = q - 1 by omega,
          show ¬ q - 2 + 1 = q by omega, show q - 2 + 2 = q by omega, show ¬ q - 2 + 3 = q by omega,
          if_false]
        obtain ⟨t, ht⟩ : ∃ t, Ee b S o (q - 2) = Ee b S o (q - 1) + t := ⟨_, (Nat.add_sub_cancel' m2).symm⟩
        rw [ht, Nat.add_sub_cancel_left, pow_add]; ring
      simp only [r0, r1, r2, show ¬ (r : ℕ) + 3 = q by omega, show ¬ (r : ℕ) = q - 1 by omega,
        show ¬ (r : ℕ) = q - 2 by omega, if_false]
      ring
  · rw [cP_low (by omega), cP_low (by omega)]
    by_cases r0 : (r : ℕ) = q
    · simp only [r0, if_true, show ¬ q + 1 = q by omega, show ¬ q = q - 1 by omega,
        show ¬ q + 2 = q by omega, show ¬ q + 3 = q by omega, if_false]
      rw [← hE]; ring
    by_cases r1 : (r : ℕ) + 1 = q
    · have : (r : ℕ) = q - 1 := by omega
      simp only [this, if_true, show ¬ q - 1 = q by omega, show q - 1 + 1 = q by omega,
        show ¬ q - 1 + 2 = q by omega, show ¬ q - 1 + 3 = q by omega, if_false]
      ring
    simp only [r0, r1, show ¬ (r : ℕ) + 2 = q by omega, show ¬ (r : ℕ) + 3 = q by omega,
      show ¬ (r : ℕ) = q - 1 by omega, if_false]
    ring

/-- **極限 `ε = 0` での割った第二因子。** -/
theorem FPp_eval0 {K : ℕ} {q : ℕ} (hq : isNum b S q) (hqQ : q ≤ Qm b S o)
    (hbpos : ∀ j, j < S → 1 ≤ b j) (hlam : ∀ h, lam h ≠ 0) (h : Fin P) (r : Fin K) :
    (FPp (θ := θ) (lam := lam) b S o q h r).eval 0 =
      (if (r : ℕ) = q then -(θ h ^ 4) / lam h else 0) + (if (r : ℕ) + 1 = q then θ h ^ 4 else 0) +
      (open Classical in if (r : ℕ) + 2 = q ∧ ¬ isNum b S (q - 1) then θ h ^ 2 else 0) := by
  classical
  have hcnt : ∀ q', q' ≤ Qm b S o → cntP b S q' ≤ cntP b S (Qm b S o) := fun q' hq' =>
    cntP_mono hq'
  have h3 : (if (r : ℕ) + 3 = q then (X : ℂ[X]) ^ (Ee b S o (q - 3) - Ee b S o (q - 1))
      else 0).eval 0 = 0 := by
    split_ifs with hr
    · have hq3 : 3 ≤ q := by omega
      have hb := hcnt (q - 1) (by omega)
      have hpos : 0 < Ee b S o (q - 3) - Ee b S o (q - 1) := by
        rcases not_two_nonnum hbpos hq hq3 with h1 | h2
        · have hs := cntP_succ (b := b) (S := S) (q - 2)
          rw [show q - 2 + 1 = q - 1 by omega, if_pos h1] at hs
          have := cntP_mono (b := b) (S := S) (show q - 3 ≤ q - 2 by omega)
          unfold Ee; omega
        · have hs := cntP_succ (b := b) (S := S) (q - 3)
          rw [show q - 3 + 1 = q - 2 by omega, if_pos h2] at hs
          have := cntP_mono (b := b) (S := S) (show q - 2 ≤ q - 1 by omega)
          unfold Ee; omega
      simp [zero_pow (by omega : Ee b S o (q - 3) - Ee b S o (q - 1) ≠ 0)]
    · simp
  simp only [FPp, eval_add]
  rw [h3, add_zero]
  congr 1
  · congr 1
    · split_ifs <;> simp [QP_eval0 hlam]
    · split_ifs <;> simp [sP_eval0, ← pow_mul]
  · by_cases hr : (r : ℕ) + 2 = q
    · have hq2 : 2 ≤ q := by omega
      rw [if_pos hr]
      have hb := hcnt (q - 1) (by omega)
      by_cases hn : isNum b S (q - 1)
      · rw [if_neg (fun h' => h'.2 hn)]
        have hs := cntP_succ (b := b) (S := S) (q - 2)
        rw [show q - 2 + 1 = q - 1 by omega, if_pos hn] at hs
        have : 0 < Ee b S o (q - 2) - Ee b S o (q - 1) := by unfold Ee; omega
        simp [zero_pow (by omega : Ee b S o (q - 2) - Ee b S o (q - 1) ≠ 0)]
      · rw [if_pos ⟨hr, hn⟩]
        have hs := cntP_succ (b := b) (S := S) (q - 2)
        rw [show q - 2 + 1 = q - 1 by omega, if_neg hn] at hs
        have : Ee b S o (q - 2) - Ee b S o (q - 1) = 0 := by unfold Ee; omega
        simp [this, sP_eval0]
    · rw [if_neg hr, if_neg (fun h' => hr h'.1)]; simp

end RectangularH3.DuetU2
