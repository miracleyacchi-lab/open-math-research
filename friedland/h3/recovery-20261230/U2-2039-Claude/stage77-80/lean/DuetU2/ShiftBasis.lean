import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.BigOperators.Intervals

/-!
# 補間の基底 `P_s` と係数抽出の恒等式（第6.15節、第8.28節、第8.40節）

`H` を次数 `p` のモニック多項式とし、`P_s` を `H / T^{p-s}` の多項式部分とする
（`P_s = Σ_{i ≤ s} h_{p-s+i} T^i`、モニックで次数 `s`、`P_p = H`）。論文の三つの事実：
* `T P_s` は `P_{s+1}` と定数だけ違う（`X_mul_Pb`）。
* `T^l P_s = P_{s+l} + (次数 l 未満)`（`s + l ≤ p`、`X_pow_mul_Pb`）。
* `H` を法とすると、`s + l ≥ p` では次数 `l` 未満（`X_pow_mul_Pb_modByMonic_high`）。
論文の恒等式 `Σ_h w_{a,h} t_h^l P_s(t_h) = 1_{s+l=a}`（`0 ≤ l ≤ a`）は、`T^l P_s mod H` の
`P_a` 成分が `1_{s+l=a}` であることで、これらから従う（`P_b` は三角な基底で、次数 `l` 未満の多項式は
`P_0, …, P_{l-1}` だけで書ける）。
-/

namespace RectangularH3.DuetU2

open Polynomial Finset

variable {K : Type*} [Field K]

/-- `P_s = Σ_{i ≤ s} h_{p-s+i} T^i`。 -/
noncomputable def Pb (H : K[X]) (p s : ℕ) : K[X] :=
  ∑ i ∈ range (s + 1), C (H.coeff (p - s + i)) * X ^ i

theorem Pb_coeff (H : K[X]) (p s k : ℕ) :
    (Pb H p s).coeff k = if k ≤ s then H.coeff (p - s + k) else 0 := by
  classical
  simp only [Pb, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem Pb_natDegree_le (H : K[X]) (p s : ℕ) : (Pb H p s).natDegree ≤ s := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [Pb_coeff, if_neg (by exact_mod_cast (not_le.mpr hk))]

theorem Pb_coeff_top (H : K[X]) (p s : ℕ) (hH : H.Monic) (hdeg : H.natDegree = p)
    (hs : s ≤ p) : (Pb H p s).coeff s = 1 := by
  rw [Pb_coeff, if_pos le_rfl, Nat.sub_add_cancel hs, ← hdeg]
  exact hH

/-- `P_p = H`。 -/
theorem Pb_top (H : K[X]) (p : ℕ) (hdeg : H.natDegree = p) : Pb H p p = H := by
  ext k
  rw [Pb_coeff, Nat.sub_self, zero_add]
  split_ifs with hk
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]

/-- `T P_s = P_{s+1} - h_{p-s-1}`（`s < p`）。 -/
theorem X_mul_Pb (H : K[X]) (p s : ℕ) (hs : s < p) :
    X * Pb H p s = Pb H p (s + 1) - C (H.coeff (p - s - 1)) := by
  ext k
  rw [coeff_sub, coeff_C, Pb_coeff]
  rcases k with _ | k
  · simp only [mul_comm X, coeff_mul_X_zero, Nat.zero_le, add_zero, if_pos]
    rw [show p - (s + 1) = p - s - 1 by omega, sub_self]
  · rw [coeff_X_mul, Pb_coeff, if_neg (Nat.succ_ne_zero k), sub_zero]
    by_cases hk : k ≤ s
    · rw [if_pos hk, if_pos (by omega)]; congr 1; omega
    · rw [if_neg hk, if_neg (by omega)]

/-- `T^l P_s = P_{s+l} + R`、`deg R < l`（`s + l ≤ p`）。 -/
theorem X_pow_mul_Pb (H : K[X]) (p s : ℕ) :
    ∀ l, s + l ≤ p → ∃ R : K[X], X ^ l * Pb H p s = Pb H p (s + l) + R ∧
      (R = 0 ∨ R.natDegree < l) := by
  intro l
  induction l with
  | zero => intro _; exact ⟨0, by simp, Or.inl rfl⟩
  | succ l ih =>
    intro hl
    obtain ⟨R, hR, hRdeg⟩ := ih (by omega)
    refine ⟨X * R - C (H.coeff (p - (s + l) - 1)), ?_, ?_⟩
    · rw [pow_succ, mul_comm (X ^ l) X, mul_assoc, hR, mul_add, X_mul_Pb H p (s + l) (by omega)]
      rw [show s + (l + 1) = s + l + 1 by omega]
      ring
    · by_cases h0 : X * R - C (H.coeff (p - (s + l) - 1)) = 0
      · exact Or.inl h0
      · right
        refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
        rw [natDegree_C, Nat.max_zero]
        rcases hRdeg with hR0 | hRd
        · rw [hR0, mul_zero, natDegree_zero]; omega
        · refine lt_of_le_of_lt natDegree_mul_le ?_
          rw [natDegree_X]; omega

/-- `H` を法として、`s + l ≥ p`（`s ≤ p`、`l < p`）なら `T^l P_s` の余りは次数 `l` 未満。 -/
theorem X_pow_mul_Pb_modByMonic_high (H : K[X]) (p s l : ℕ) (hH : H.Monic)
    (hdeg : H.natDegree = p) (hs : s ≤ p) (hsl : p ≤ s + l) (hl : l < p) :
    ((X ^ l * Pb H p s) %ₘ H = 0) ∨ ((X ^ l * Pb H p s) %ₘ H).natDegree < l := by
  obtain ⟨R, hR, hRdeg⟩ := X_pow_mul_Pb H p s (p - s) (by omega)
  rw [show s + (p - s) = p by omega, Pb_top H p hdeg] at hR
  have hsplit : X ^ l * Pb H p s = X ^ (s + l - p) * H + X ^ (s + l - p) * R := by
    rw [← mul_add, ← hR, ← mul_assoc, ← pow_add]
    congr 2; omega
  have hlow : (X ^ (s + l - p) * R = 0) ∨ (X ^ (s + l - p) * R).natDegree < l := by
    rcases hRdeg with h0 | hd
    · left; rw [h0, mul_zero]
    · by_cases hz : X ^ (s + l - p) * R = 0
      · exact Or.inl hz
      · right
        refine lt_of_le_of_lt natDegree_mul_le ?_
        rw [natDegree_X_pow]; omega
  have hdeg' : (X ^ (s + l - p) * R).degree < H.degree := by
    rw [degree_eq_natDegree hH.ne_zero, hdeg]
    rcases hlow with h0 | hd
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    · exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (lt_trans hd hl))
  have hmod : (X ^ l * Pb H p s) %ₘ H = X ^ (s + l - p) * R :=
    (div_modByMonic_unique (X ^ (s + l - p)) _ hH ⟨by rw [hsplit]; ring, hdeg'⟩).2
  rw [hmod]; exact hlow

/-! ## 三角な基底としての `P_b` と係数抽出 -/

section Basis

variable (H : K[X]) (p : ℕ) (hH : H.Monic) (hdeg : H.natDegree = p)

include hH hdeg in
/-- 次数 `m` 未満（`m ≤ p`）の多項式は `P_0, …, P_{m-1}` の一次結合。 -/
theorem expand_Pb : ∀ m, m ≤ p → ∀ f : K[X], (f = 0 ∨ f.natDegree < m) →
    ∃ c : ℕ → K, f = ∑ b ∈ range m, c b • Pb H p b ∧ ∀ b, m ≤ b → c b = 0 := by
  intro m
  induction m with
  | zero =>
    intro _ f hf
    rcases hf with h0 | h
    · exact ⟨0, by simp [h0], fun _ _ => rfl⟩
    · omega
  | succ m ih =>
    intro hm f hf
    set g := f - f.coeff m • Pb H p m with hg
    have hgdeg : g = 0 ∨ g.natDegree < m := by
      by_cases hg0 : g = 0
      · exact Or.inl hg0
      · right
        have hle : g.natDegree ≤ m := by
          refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · rcases hf with h0 | h
            · rw [h0, natDegree_zero]; exact Nat.zero_le _
            · omega
          · exact (natDegree_smul_le _ _).trans (Pb_natDegree_le H p m)
        have hcm : g.coeff m = 0 := by
          rw [hg, coeff_sub, coeff_smul, Pb_coeff_top H p m hH hdeg (by omega), smul_eq_mul,
            mul_one, sub_self]
        rcases Nat.lt_or_ge g.natDegree m with h | h
        · exact h
        · exfalso
          have : g.natDegree = m := le_antisymm hle h
          rw [← this] at hcm
          exact hg0 (leadingCoeff_eq_zero.mp hcm)
    obtain ⟨c, hc, hc0⟩ := ih (by omega) g hgdeg
    refine ⟨Function.update c m (f.coeff m), ?_, fun b hb => ?_⟩
    · rw [Finset.sum_range_succ, Function.update_self]
      have : ∑ b ∈ range m, Function.update c m (f.coeff m) b • Pb H p b =
          ∑ b ∈ range m, c b • Pb H p b := by
        refine Finset.sum_congr rfl (fun b hb => ?_)
        rw [Function.update_of_ne (by simp at hb; omega)]
      rw [this, ← hc, hg, sub_add_cancel]
    · rw [Function.update_of_ne (by omega)]; exact hc0 b (by omega)

include hH hdeg in
/-- 係数は一意（`P_b` は三角でモニック）。 -/
theorem Pb_coord_unique : ∀ m, m ≤ p → ∀ d : ℕ → K,
    ∑ b ∈ range m, d b • Pb H p b = 0 → ∀ b, b < m → d b = 0 := by
  intro m
  induction m with
  | zero => intro _ _ _ b hb; omega
  | succ m ih =>
    intro hm d hsum b hb
    rw [Finset.sum_range_succ] at hsum
    have hlow : (∑ b ∈ range m, d b • Pb H p b).coeff m = 0 := by
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero (fun b' hb' => ?_)
      rw [coeff_smul, coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (Pb_natDegree_le H p b') (by simpa using hb')), smul_zero]
    have hdm : d m = 0 := by
      have := congrArg (fun f => f.coeff m) hsum
      simp only [coeff_add, hlow, zero_add, coeff_smul, smul_eq_mul, coeff_zero] at this
      rwa [Pb_coeff_top H p m hH hdeg (by omega), mul_one] at this
    rcases Nat.lt_or_ge b m with h | h
    · rw [hdm, zero_smul, add_zero] at hsum
      exact ih (by omega) d hsum b h
    · have : b = m := by omega
      rw [this]; exact hdm

include hH hdeg in
/-- **係数抽出の恒等式（第6.15節・第8.28節）。** `l ≤ a < p`、`s < p` なら、`T^l P_s mod H` を
`P_b` で展開したときの `P_a` の係数は `1_{s+l=a}`。 -/
theorem coeff_extraction (s l a : ℕ) (hs : s < p) (hla : l ≤ a) (ha : a < p) :
    ∃ c : ℕ → K, (X ^ l * Pb H p s) %ₘ H = ∑ b ∈ range p, c b • Pb H p b ∧
      c a = if s + l = a then 1 else 0 := by
  classical
  by_cases hsl : s + l < p
  · obtain ⟨R, hR, hRdeg⟩ := X_pow_mul_Pb H p s l hsl.le
    obtain ⟨c, hc, hc0⟩ := expand_Pb H p hH hdeg l (by omega) R hRdeg
    have hdegf : (X ^ l * Pb H p s).degree < H.degree := by
      rw [degree_eq_natDegree hH.ne_zero, hdeg]
      refine lt_of_le_of_lt (degree_mul_le _ _) ?_
      rw [degree_X_pow]
      refine lt_of_le_of_lt (add_le_add le_rfl (degree_le_of_natDegree_le (Pb_natDegree_le H p s))) ?_
      exact_mod_cast (show l + s < p by omega)
    refine ⟨Function.update c (s + l) (c (s + l) + 1), ?_, ?_⟩
    · rw [(modByMonic_eq_self_iff hH).mpr hdegf, hR, hc]
      have hext : ∀ b ∈ range p, Function.update c (s + l) (c (s + l) + 1) b • Pb H p b =
          c b • Pb H p b + (if b = s + l then Pb H p b else 0) := by
        intro b _
        by_cases hb : b = s + l
        · subst hb; rw [Function.update_self, add_smul, one_smul, if_pos rfl]
        · rw [Function.update_of_ne hb, if_neg hb, add_zero]
      rw [Finset.sum_congr rfl hext, Finset.sum_add_distrib, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_range.mpr hsl)]
      have hsplit : ∑ b ∈ range p, c b • Pb H p b = ∑ b ∈ range l, c b • Pb H p b := by
        rw [← Finset.sum_range_add_sum_Ico _ (show l ≤ p by omega)]
        rw [Finset.sum_eq_zero (s := Finset.Ico l p) (fun b hb => by
          rw [hc0 b (Finset.mem_Ico.mp hb).1, zero_smul]), add_zero]
      rw [hsplit, add_comm]
    · by_cases h : s + l = a
      · rw [if_pos h, ← h, Function.update_self, hc0 (s + l) (by omega), zero_add]
      · rw [if_neg h, Function.update_of_ne (Ne.symm h), hc0 a hla]
  · push Not at hsl
    have hr := X_pow_mul_Pb_modByMonic_high H p s l hH hdeg hs.le hsl (by omega)
    obtain ⟨c, hc, hc0⟩ := expand_Pb H p hH hdeg l (by omega) _ hr
    refine ⟨c, ?_, ?_⟩
    · rw [hc, ← Finset.sum_range_add_sum_Ico _ (show l ≤ p by omega)]
      rw [Finset.sum_eq_zero (s := Finset.Ico l p) (fun b hb => by
        rw [hc0 b (Finset.mem_Ico.mp hb).1, zero_smul]), add_zero]
    · rw [if_neg (by omega), hc0 a hla]

end Basis

end RectangularH3.DuetU2
