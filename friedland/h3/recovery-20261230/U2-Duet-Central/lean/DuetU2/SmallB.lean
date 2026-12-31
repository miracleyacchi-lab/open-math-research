import DuetU2.Eta72
import Mathlib.Tactic.LinearCombination

/-!
# 第8.40節：極限の消滅形式から (72) の解へ（P < 2l）

第二座標の位置 `q` ごとの評価ベクトル `x_q ∈ U = ker N_e`（固有基底での座標）が、
極限の関係
* 番号付きの位置：`x_{start i + m} = λ (x_{start i + m - 1} + [m = 1, i ≥ 1] θ x_{start i - 1})`、
* 通常列：`Σ_{ρ < o} τ^ρ x_{K - o + ρ} = 0`（`τ = θ²`）
を満たすとき、区間の初期ベクトル `Z_i = x_{start i} + [i ≥ 1] θ x_{start i - 1}` は固有基底の (72) の解で
（`zof_mem`）、`Z = 0` なら全ての `x_q` が零（`zof_inj`）。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule

variable {P v : ℕ}

/-- 区間 `i` の先頭位置 `Σ_{i' < i} (b_{i'} + 1)`。 -/
def startP (b : ℕ → ℕ) (i : ℕ) : ℕ := ∑ i' ∈ range i, (b i' + 1)

theorem startP_succ (b : ℕ → ℕ) (i : ℕ) : startP b (i + 1) = startP b i + b i + 1 := by
  simp [startP, sum_range_succ]; ring

theorem startP_ge (b : ℕ → ℕ) (i : ℕ) : i ≤ startP b i := by
  induction i with
  | zero => simp [startP]
  | succ i ih => rw [startP_succ]; omega

theorem startP_mono (b : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : startP b i ≤ startP b j := by
  induction j with
  | zero => simp at h; subst h; rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := ih (by omega); rw [startP_succ]; omega
    · rw [show i = j + 1 by omega]

/-- 区間の初期ベクトル。 -/
def Zof (b : ℕ → ℕ) (S : ℕ) (θ : Fin P → ℂ) (x : ℕ → Fin P → ℂ) : Fin (S + 1) × Fin P → ℂ :=
  fun ih => x (startP b ih.1) ih.2 + if 1 ≤ (ih.1 : ℕ) then θ ih.2 * x (startP b ih.1 - 1) ih.2 else 0

/-- 極限の関係。 -/
structure LimRel (b : ℕ → ℕ) (S o : ℕ) (lam θ : Fin P → ℂ) (Ne : Fin v → Fin P → ℂ)
    (x : ℕ → Fin P → ℂ) : Prop where
  hU : ∀ q, q < startP b S + b S + 2 → ∀ c, ∑ h, Ne c h * x q h = 0
  hord : ∀ h, ∑ ρ ∈ range o, (θ h ^ 2) ^ ρ * x (startP b S + b S + 2 - o + ρ) h = 0
  hnum : ∀ i, i ≤ S → ∀ m, 1 ≤ m → m ≤ b i → ∀ h,
    x (startP b i + m) h = lam h * (x (startP b i + m - 1) h +
      if m = 1 ∧ 1 ≤ i then θ h * x (startP b i - 1) h else 0)

variable {b : ℕ → ℕ} {S o : ℕ} {lam θ : Fin P → ℂ} {Ne : Fin v → Fin P → ℂ} {x : ℕ → Fin P → ℂ}

theorem limrel_pow (hL : LimRel b S o lam θ Ne x) (i : ℕ) (hi : i ≤ S) :
    ∀ m, m ≤ b i → ∀ h, x (startP b i + m) h =
      lam h ^ m * (x (startP b i) h + if 1 ≤ i ∧ 1 ≤ m then θ h * x (startP b i - 1) h else 0) := by
  intro m
  induction m with
  | zero => intro _ h; simp
  | succ m ih =>
    intro hm h
    rw [hL.hnum i hi (m + 1) (by omega) hm h, show startP b i + (m + 1) - 1 = startP b i + m by omega]
    rcases m with _ | m
    · simp only [zero_add, pow_one, add_zero, true_and]
      by_cases hi1 : 1 ≤ i <;> simp [hi1]
    · rw [ih (by omega) h]
      simp only [show ¬ (m + 1 + 1 = 1) by omega, false_and, if_false, add_zero,
        show (1 ≤ m + 1) by omega, and_true, show (1 ≤ m + 1 + 1) by omega]
      ring

/-- **極限の消滅形式は (72) の解を与える。** -/
theorem zof_mem (hθ : ∀ h, θ h ^ 3 = 1) (hbpos : ∀ j, j < S → 1 ≤ b j)
    (ho : (o = 2 ∧ (S = 0 ∨ 1 ≤ b S)) ∨ (o = 3 ∧ b S = 0 ∧ 1 ≤ S))
    (hL : LimRel b S o lam θ Ne x) :
    Zof b S θ x ∈ Sol72 S (fun i c h => Ne c h * lam h ^ i)
      (fun j c h => Ne c h * θ h * lam h ^ b j) b := by
  have hK : ∀ i, i ≤ S → startP b i + b i ≤ startP b S + b S := fun i hi => by
    rcases Nat.lt_or_ge i S with h | h
    · have := startP_mono b (show i + 1 ≤ S by omega); rw [startP_succ] at this; omega
    · rw [show i = S by omega]
  -- 区間 `i` の値 `x_{start i + m} = λ^m Z_i`（`1 ≤ m`）
  have hval : ∀ (i : Fin (S + 1)) m, 1 ≤ m → m ≤ b i → ∀ h,
      x (startP b i + m) h = lam h ^ m * Zof b S θ x (i, h) := by
    intro i m hm1 hm h
    rw [limrel_pow hL i (by omega) m hm h, Zof]
    by_cases hi : 1 ≤ (i : ℕ) <;> simp [hi, hm1]
  rw [mem_sol72_iff]
  refine ⟨fun c => ?_, fun j i c hi1 hi2 => ?_, fun j c => ?_, fun c => ?_⟩
  · have := hL.hU (startP b 0) (by simp [startP]) c
    simpa [Zof, mul_comm] using this
  · have := hL.hU (startP b j + i) (by have := hK j (by omega); omega) c
    rw [← this]
    refine sum_congr rfl (fun h _ => ?_)
    rw [hval j i hi1 hi2 h]; ring
  · -- つなぎ：`Z_{j+1} = x_{L} + θ x_{start (j+1) - 1}`、`x_{start(j+1)-1} = λ^{b_j} Z_j`
    have hlast : ∀ h, x (startP b (j.succ : ℕ) - 1) h = lam h ^ b j * Zof b S θ x (Fin.castSucc j, h) := by
      intro h
      have e : startP b (j.succ : ℕ) - 1 = startP b (Fin.castSucc j : ℕ) + b j := by
        simp only [Fin.val_succ, Fin.val_castSucc]; rw [startP_succ]; omega
      rw [e]
      exact hval (Fin.castSucc j) (b j) (hbpos j j.2) le_rfl h
    have hU := hL.hU (startP b (j.succ : ℕ))
      (by have := hK (j + 1) (by omega); simp only [Fin.val_succ]; have := hbpos j j.2; omega) c
    have : ∀ h, Zof b S θ x (j.succ, h) * (Ne c h * lam h ^ 0) =
        Ne c h * x (startP b (j.succ : ℕ)) h +
          Zof b S θ x (Fin.castSucc j, h) * (Ne c h * θ h * lam h ^ b j) := by
      intro h
      simp only [Zof, Fin.val_succ, show 1 ≤ (j : ℕ) + 1 by omega, if_true]
      rw [show startP b ((j : ℕ) + 1) - 1 = startP b (j.succ : ℕ) - 1 by simp, hlast h]
      simp only [Zof, Fin.val_castSucc]; ring
    simp only [this, sum_add_distrib, hU, zero_add]
  · -- 末端
    have hU' := hL.hU (startP b S + b S + 1) (by omega) c
    rcases ho with ⟨rfl, hS⟩ | ⟨rfl, hb0, hS1⟩
    · -- `x_last + τ x_end = 0`
      have hlast : ∀ h, x (startP b S + b S) h = lam h ^ b S * Zof b S θ x (Fin.last S, h) := by
        intro h
        rcases hS with hS0 | hbS
        · by_cases hb : 1 ≤ b S
          · exact hval (Fin.last S) (b S) hb le_rfl h
          · simp only [show b S = 0 by omega, add_zero, pow_zero, one_mul, Zof, Fin.val_last]
            simp [hS0]
        · exact hval (Fin.last S) (b S) hbS le_rfl h
      have hrel : ∀ h, θ h * x (startP b S + b S) h = - x (startP b S + b S + 1) h := by
        intro h
        have := hL.hord h
        simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul, pow_one,
          show startP b S + b S + 2 - 2 = startP b S + b S by omega] at this
        have e : θ h * (θ h ^ 2 * x (startP b S + b S + 1) h) = x (startP b S + b S + 1) h := by
          rw [← mul_assoc, ← pow_succ', hθ h, one_mul]
        rw [show startP b S + b S + 0 = startP b S + b S by omega] at this
        linear_combination θ h * this - e
      have : ∀ h, Zof b S θ x (Fin.last S, h) * (Ne c h * θ h * lam h ^ b S) =
          - (Ne c h * x (startP b S + b S + 1) h) := by
        intro h; rw [← mul_neg, ← hrel h, hlast h]; ring
      simp only [this, sum_neg_distrib, hU', neg_zero]
    · -- `x_{K-3} + τ x_{K-2} + τ² x_{K-1} = 0`
      have hS' : startP b S - 1 + 1 = startP b S := by have := startP_ge b S; omega
      have hrel : ∀ h, θ h * Zof b S θ x (Fin.last S, h) = - x (startP b S + b S + 1) h := by
        intro h
        have := hL.hord h
        simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul, pow_one, hb0,
          add_zero, show startP b S + 2 - 3 = startP b S - 1 by omega] at this
        rw [show startP b S - 1 + 1 = startP b S by omega,
          show startP b S - 1 + 2 = startP b S + 1 by omega] at this
        simp only [Zof, Fin.val_last, show 1 ≤ S by omega, if_true, hb0, add_zero]
        have e3 := hθ h
        linear_combination θ h ^ 2 * this -
          (θ h * x (startP b S) h + (θ h ^ 3 + 1) * x (startP b S + 1) h) * e3
      have : ∀ h, Zof b S θ x (Fin.last S, h) * (Ne c h * θ h * lam h ^ b S) =
          - (Ne c h * x (startP b S + b S + 1) h) := by
        intro h
        have hr := hrel h
        rw [hb0] at hr ⊢
        simp only [add_zero, pow_zero, mul_one] at hr ⊢
        linear_combination Ne c h * hr
      simp only [this, sum_neg_distrib, hU', neg_zero]

/-- **単射性：`Z = 0` なら全ての `x_q = 0`。** -/
theorem zof_inj (hθ : ∀ h, θ h ^ 3 = 1) (hbpos : ∀ j, j < S → 1 ≤ b j)
    (ho : (o = 2 ∧ (S = 0 ∨ 1 ≤ b S)) ∨ (o = 3 ∧ b S = 0 ∧ 1 ≤ S))
    (hL : LimRel b S o lam θ Ne x) (hZ : Zof b S θ x = 0) :
    ∀ q, q < startP b S + b S + 2 → x q = 0 := by
  have hZ' : ∀ (i : Fin (S + 1)) h, Zof b S θ x (i, h) = 0 := fun i h => congrFun hZ (i, h)
  -- 区間の中は零、区間の先頭も零（帰納法）
  have hin : ∀ i, i ≤ S → ∀ m, m ≤ b i → x (startP b i + m) = 0 := by
    intro i
    induction i with
    | zero =>
      intro _ m hm; funext h
      rw [limrel_pow hL 0 (by omega) m hm h]
      have := hZ' 0 h
      simp only [Zof, Fin.val_zero, show ¬ (1 ≤ 0) by omega, if_false, add_zero] at this
      simp [this]
    | succ i ih =>
      intro hi m hm; funext h
      have hprev : x (startP b (i + 1) - 1) h = 0 := by
        have e : startP b (i + 1) - 1 = startP b i + b i := by rw [startP_succ]; omega
        rw [e, ih (by omega) (b i) le_rfl]; rfl
      have h0 : x (startP b (i + 1)) h = 0 := by
        have := hZ' ⟨i + 1, by omega⟩ h
        simp only [Zof, show 1 ≤ i + 1 by omega, if_true, hprev, mul_zero, add_zero] at this
        exact this
      rw [limrel_pow hL (i + 1) hi m hm h, h0, hprev]; simp
  intro q hq
  -- `q` は区間の中か末尾
  by_cases hqe : q = startP b S + b S + 1
  · funext h
    have hlast : x (startP b S + b S) h = 0 := by rw [hin S le_rfl (b S) le_rfl]; rfl
    have := hL.hord h
    rcases ho with ⟨rfl, -⟩ | ⟨rfl, hb0, hS1⟩
    · simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul, pow_one,
        show startP b S + b S + 2 - 2 = startP b S + b S by omega, add_zero, hlast] at this
      rw [hqe]
      have hθ0 : θ h ≠ 0 := fun h0 => by have := hθ h; rw [h0] at this; norm_num at this
      simpa [hθ0] using this
    · have hS' : 1 ≤ startP b S := (startP_ge b S).trans' hS1
      have hm1 : x (startP b S - 1) h = 0 := by
        obtain ⟨S', rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
        have e : startP b (S' + 1) - 1 = startP b S' + b S' := by rw [startP_succ]; omega
        rw [e, hin S' (by omega) (b S') le_rfl]; rfl
      simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul, pow_one, hb0,
        add_zero, show startP b S + 2 - 3 = startP b S - 1 by omega,
        show startP b S - 1 + 1 = startP b S by omega,
        show startP b S - 1 + 2 = startP b S + 1 by omega, hm1] at this
      have h0 : x (startP b S) h = 0 := by
        have := hin S le_rfl 0 (by omega); simp only [add_zero] at this; rw [this]; rfl
      rw [h0, mul_zero, zero_add] at this
      rw [hqe, hb0, add_zero]
      have hθ0 : θ h ≠ 0 := fun h0 => by have := hθ h; rw [h0] at this; norm_num at this
      simpa [hθ0] using this
  · -- `q ≤ start S + b S`：ある区間 `i` で `start i ≤ q ≤ start i + b i`
    have hq' : q ≤ startP b S + b S := by omega
    have : ∃ i, i ≤ S ∧ startP b i ≤ q ∧ q ≤ startP b i + b i := by
      by_contra hne
      push Not at hne
      -- `start i ≤ q` は全ての `i ≤ S` で成り立つ（帰納法）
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
    obtain ⟨i, hi, h1, h2⟩ := this
    have := hin i hi (q - startP b i) (by omega)
    rwa [show startP b i + (q - startP b i) = q by omega] at this

end RectangularH3.DuetU2
