import DuetU2.DivDiff828
import DuetU2.StripCarry
import DuetU2.SpanLimit
import DuetU2.Combin85

/-!
# 補題8.5（P ≥ 2l）の組み立て、その一：係数の配置と極限

第8.28節の配置を次のように具体化する（論文の連なりの並べ替えは使わず、列番号順に指数を振る）。

* 最後の区間（番号 `L = nI - 1`）を通常区間とし、その理想多項式 `Σ_{r<w₀} T^r e_{sc_L + r}` を
  `P_s` 基底で表した係数を指数 `0, …, w₀-1` に置く（`w₀ = min(w_L, K - sc_L)`）。
* 指数 `w₀` は空けておき（論文の「一回切る」）、差商区間の列 `col` には指数 `w₀ + 1 + col` を使う。
  列の途中の切れ目では前後の区間が同じ列を表すので、同じ指数を共有する。
* 列 `col` の係数には `η^{ddPow col}` を掛ける。`ddPow` は区間内で一定で、列頭で始まる区間の直前で
  1 だけ大きい（`Combin85`）。差商区間の幅は `u` か `u-1`（`u = q`（`v = 0`）、`q+2`（`v > 0`））。

差商区間 `m` の第二因子 `Σ_{i<u} t^{u-1-i} c_{a_m - i}` を `η^{ddPowI m}` で割ると、`η = 0` で
`t^{u-w_m} Σ_{r<w_m} t^r e_{sc_m + r}` と、幅が `u-1` かつ列の途中で始まるときだけ前区間の
末尾の一つ前の列 `e_{sc_m - 1}` が残る（`dPoly_eq`、`dScal_eval_zero`）。
-/

namespace RectangularH3.DuetU2

open Polynomial Finset Matrix

/-! ### 一般の補題 -/

/-- 第二因子の和の並べ替え。 -/
theorem reindex_sf {F M : Type*} [Field F] [AddCommGroup M] [Module F M] (x : F) (f : ℕ → M)
    (u w a : ℕ) (hwu : w ≤ u) (huw : u ≤ w + 1) (ha : u ≤ a + 1) :
    ∑ i ∈ range u, x ^ (u - 1 - i) • f (a - i) =
      ∑ r ∈ range w, x ^ (u - w + r) • f (a + 1 - w + r) + (if w < u then f (a - w) else 0) := by
  rcases Nat.lt_or_ge w u with h | h
  · have hu : u = w + 1 := by omega
    subst hu
    rw [sum_range_succ, if_pos h, ← sum_range_reflect (fun i => x ^ (w + 1 - 1 - i) • f (a - i)) w]
    congr 1
    · refine sum_congr rfl (fun r hr => ?_)
      have hr' := mem_range.mp hr
      congr 1 <;> congr 1 <;> omega
    · simp
  · have hu : u = w := le_antisymm h hwu
    subst hu
    rw [if_neg (lt_irrefl _), add_zero, ← sum_range_reflect (fun i => x ^ (u - 1 - i) • f (a - i)) u]
    refine sum_congr rfl (fun r hr => ?_)
    have hr' := mem_range.mp hr
    congr 1 <;> congr 1 <;> omega

/-- 単位ベクトル（範囲外の列は零）。 -/
def ecol {F : Type*} [Field F] {K : ℕ} (c : ℕ) : Fin K → F := fun k => if (k : ℕ) = c then 1 else 0

/-- 通常区間の理想多項式の `P_s` 基底での係数。 -/
theorem ord_coeffs {F : Type*} [Field F] {p : ℕ} (tb : Fin p → F) (K c0 w0 : ℕ) (hw : w0 ≤ p) :
    ∃ cord : ℕ → Fin K → F, ∀ x : F,
      ∑ s ∈ range w0, (Pb (H0 tb) p s).eval x • cord s =
        ∑ r ∈ range w0, x ^ r • (ecol (c0 + r) : Fin K → F) := by
  classical
  have hex : ∀ r, ∃ α : ℕ → F, r < w0 →
      (X ^ r : F[X]) = ∑ b ∈ range w0, α b • Pb (H0 tb) p b := by
    intro r
    by_cases hr : r < w0
    · obtain ⟨α, hα, -⟩ := expand_Pb (H0 tb) p (H0_monic tb) (H0_natDegree tb) w0 hw (X ^ r)
        (Or.inr (by rw [natDegree_X_pow]; exact hr))
      exact ⟨α, fun _ => hα⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose α hα using hex
  refine ⟨fun s => ∑ r ∈ range w0, α r s • (ecol (c0 + r) : Fin K → F), fun x => ?_⟩
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl (fun r hr => ?_)
  rw [← sum_smul]
  congr 1
  have := congrArg (eval x) (hα r (mem_range.mp hr))
  rw [eval_pow, eval_X, eval_finsetSum] at this
  rw [this]
  refine sum_congr rfl (fun b _ => ?_)
  rw [eval_smul, smul_eq_mul, mul_comm]

/-- 消滅形式の第 `c` 列（範囲外は零）。 -/
def colOf {F : Type*} [Field F] {K l : ℕ} (Xf : Fin K × Fin l → F) (c : ℕ) : Fin l → F :=
  fun b => if hc : c < K then Xf (⟨c, hc⟩, b) else 0

theorem dot_tensor {F : Type*} [Field F] {K l : ℕ} (Xf : Fin K × Fin l → F) (y : Fin K → F)
    (z : Fin l → F) :
    Xf ⬝ᵥ (fun x => y x.1 * z x.2) = ∑ k, y k * (z ⬝ᵥ fun b => Xf (k, b)) := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl (fun k _ => ?_)
  rw [dotProduct, mul_sum]
  exact sum_congr rfl (fun b _ => by ring)

theorem sum_ecol {F : Type*} [Field F] {K l : ℕ} (Xf : Fin K × Fin l → F) (z : Fin l → F)
    (c : ℕ) : ∑ k : Fin K, (ecol c : Fin K → F) k * (z ⬝ᵥ fun b => Xf (k, b)) =
      z ⬝ᵥ colOf Xf c := by
  classical
  by_cases hc : c < K
  · rw [sum_eq_single ⟨c, hc⟩]
    · simp only [ecol, if_true, one_mul]
      congr 1; funext b; simp [colOf, hc]
    · intro k _ hk
      have : (k : ℕ) ≠ c := fun h => hk (Fin.ext h)
      simp [ecol, this]
    · simp
  · rw [sum_eq_zero (fun k _ => by
      have : (k : ℕ) ≠ c := by omega
      simp [ecol, this])]
    have : colOf Xf c = 0 := by funext b; simp [colOf, hc]
    rw [this, dotProduct_zero]

/-! ### 配置 -/

section Config

variable (l v q K nI : ℕ)

/-- 差商区間の最大幅 `u`。 -/
def uOf : ℕ := if v = 0 then q else q + 2

/-- 通常区間の指数の数 `w₀ = min(w_L, K - sc_L)`。 -/
def w0Of : ℕ :=
  min (width l v q (startRow l (q * l + v) (nI - 1))) (K - startCol l (q * l + v) (nI - 1))

/-- 差商区間 `m` の末尾の指数 `a_m = w₀ + 1 + sc_m + w_m - 1`。 -/
def aOf (m : ℕ) : ℕ :=
  w0Of l v q K nI + 1 + startCol l (q * l + v) m + width l v q (startRow l (q * l + v) m) - 1

/-- 係数 `c_s`（`η` の多項式）。 -/
noncomputable def cPoly (cord : ℕ → Fin K → ℂ) (s : ℕ) (k : Fin K) : ℂ[X] :=
  if s < w0Of l v q K nI then C (cord s k)
  else if w0Of l v q K nI + 1 ≤ s ∧ (k : ℕ) = s - (w0Of l v q K nI + 1) then
    X ^ ddPow l v q (nI - 1) (s - (w0Of l v q K nI + 1))
  else 0

/-- 傾き `x` での第二ベクトル（`η` の多項式）。 -/
noncomputable def yPoly {p : ℕ} (tb : Fin p → ℂ) (cord : ℕ → Fin K → ℂ) (x : ℂ) (k : Fin K) :
    ℂ[X] :=
  ∑ s ∈ range p, (Pb (H0 tb) p s).eval x • cPoly l v q K nI cord s k

/-- 差商区間 `m` の第二因子（`η` の多項式）。 -/
noncomputable def dPoly (cord : ℕ → Fin K → ℂ) (x : ℂ) (m : ℕ) (k : Fin K) : ℂ[X] :=
  ∑ i ∈ range (uOf v q), x ^ (uOf v q - 1 - i) • cPoly l v q K nI cord (aOf l v q K nI m - i) k

/-- 倍率 `η^{ddPowI m}` を除いた第二因子。 -/
noncomputable def dScal (x : ℂ) (m : ℕ) (k : Fin K) : ℂ[X] :=
  ∑ r ∈ range (width l v q (startRow l (q * l + v) m)),
      x ^ (uOf v q - width l v q (startRow l (q * l + v) m) + r) •
        (if (k : ℕ) = startCol l (q * l + v) m + r then (1 : ℂ[X]) else 0) +
    (if width l v q (startRow l (q * l + v) m) < uOf v q ∧ 1 ≤ m ∧
        (k : ℕ) = startCol l (q * l + v) m - 1 then
      X ^ (ddPow l v q (nI - 1) (startCol l (q * l + v) m - 1) - ddPowI l v q (nI - 1) m)
    else 0)

end Config

section Facts

variable {l v q K nI : ℕ}

theorem width_le_u (hv : v < l) (m : ℕ) :
    width l v q (startRow l (q * l + v) m) ≤ uOf v q ∧
      uOf v q ≤ width l v q (startRow l (q * l + v) m) + 1 := by
  unfold uOf
  split_ifs with hv0
  · subst hv0; rw [width_v0]; omega
  · have h1 := width_pos_v (ℓ := l) (v := v) (q := q) (by omega) (startRow l (q * l + v) m)
    have h2 := width_le (ℓ := l) (v := v) (q := q) (startRow l (q * l + v) m)
    omega

/-- 差商区間の第二因子の分解。 -/
theorem dPoly_eq (hv : v < l) (hq : 2 ≤ q) (cord : ℕ → Fin K → ℂ) (x : ℂ) (m : ℕ)
    (hmL : m < nI - 1) (k : Fin K) :
    dPoly l v q K nI cord x m k =
      X ^ ddPowI l v q (nI - 1) m * dScal l v q K nI x m k := by
  classical
  set sc := startCol l (q * l + v) m with hsc
  set w := width l v q (startRow l (q * l + v) m) with hw
  set u := uOf v q with hu
  set w0 := w0Of l v q K nI with hw0
  set L := nI - 1 with hL
  obtain ⟨hwu, huw⟩ := width_le_u (q := q) hv m
  rw [← hw, ← hu] at hwu huw
  have hwq : q ≤ w := width_ge _
  have ha : aOf l v q K nI m = w0 + 1 + sc + w - 1 := rfl
  unfold dPoly
  rw [← hu, reindex_sf x (fun s => cPoly l v q K nI cord s k) u w (aOf l v q K nI m) hwu huw
    (by rw [ha]; omega)]
  unfold dScal
  rw [← hsc, ← hw, ← hu, ← hL, mul_add, mul_sum]
  congr 1
  · refine sum_congr rfl (fun r hr => ?_)
    have hr' := mem_range.mp hr
    rw [mul_smul_comm]
    congr 1
    have hidx : aOf l v q K nI m + 1 - w + r = w0 + 1 + (sc + r) := by rw [ha]; omega
    simp only [hidx, cPoly, ← hw0]
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
    have hpow : ddPow l v q L (sc + r) = ddPowI l v q L m :=
      ddPow_in hv (by omega) L m (sc + r) (by omega) (by omega)
    by_cases hk : (k : ℕ) = sc + r
    · rw [if_pos ⟨by omega, hk⟩, if_pos hk, hpow, mul_one]
    · rw [if_neg (fun h => hk h.2), if_neg hk, mul_zero]
  · have hidx : aOf l v q K nI m - w = w0 + 1 + sc - 1 := by rw [ha]; omega
    by_cases hwu' : w < u
    · rw [if_pos hwu', hidx]
      by_cases hm1 : 1 ≤ m
      · have hsc1 : 1 ≤ sc := by
          have := startCol_lt (ℓ := l) (v := v) (q := q) hv (by omega) (show 0 < m by omega)
          rw [startCol_zero] at this; omega
        have hidx' : w0 + 1 + sc - 1 = w0 + 1 + (sc - 1) := by omega
        rw [hidx']
        unfold cPoly
        rw [← hw0, if_neg (by omega), Nat.add_sub_cancel_left]
        have hge : ddPowI l v q L m ≤ ddPow l v q L (sc - 1) := by
          by_cases hro : startRow l (q * l + v) m = 0
          · rw [ddPow_prev_eq hv (by omega) L m hm1 hmL hro]; omega
          · rw [ddPow_prev_ne hv (by omega) L m hm1 hro]
        by_cases hk : (k : ℕ) = sc - 1
        · rw [if_pos ⟨by omega, hk⟩, if_pos ⟨hwu', hm1, hk⟩, ← pow_add, Nat.add_sub_cancel' hge]
        · rw [if_neg (fun h => hk h.2), if_neg (fun h => hk h.2.2), mul_zero]
      · have hm0 : m = 0 := by omega
        have hsc0 : sc = 0 := by rw [hsc, hm0]; exact startCol_zero
        rw [hsc0, if_neg (fun h => hm1 h.2.1), mul_zero]
        unfold cPoly
        rw [← hw0, if_neg (by omega), if_neg (by omega)]
    · rw [if_neg hwu', if_neg (fun h => hwu' h.1), mul_zero]

/-- 倍率を除いた第二因子の `η = 0` での値。 -/
theorem dScal_eval_zero (hv : v < l) (hq : 2 ≤ q) (x : ℂ) (m : ℕ) (hmL : m < nI - 1)
    (k : Fin K) :
    (dScal l v q K nI x m k).eval 0 =
      ∑ r ∈ range (width l v q (startRow l (q * l + v) m)),
        x ^ (uOf v q - width l v q (startRow l (q * l + v) m) + r) *
          (ecol (startCol l (q * l + v) m + r) : Fin K → ℂ) k +
      (if width l v q (startRow l (q * l + v) m) < uOf v q ∧ 1 ≤ m ∧
          startRow l (q * l + v) m ≠ 0 then
        (ecol (startCol l (q * l + v) m - 1) : Fin K → ℂ) k else 0) := by
  classical
  unfold dScal
  rw [eval_add, eval_finsetSum]
  congr 1
  · refine sum_congr rfl (fun r _ => ?_)
    rw [eval_smul, smul_eq_mul]
    congr 1
    unfold ecol
    split_ifs <;> simp
  · by_cases h1 : width l v q (startRow l (q * l + v) m) < uOf v q ∧ 1 ≤ m
    · by_cases hro : startRow l (q * l + v) m = 0
      · simp only [hro, ne_eq, not_true_eq_false, and_false, if_false]
        rw [ddPow_prev_eq hv (by omega) (nI - 1) m h1.2 hmL hro]
        split_ifs <;> simp
      · rw [ddPow_prev_ne hv (by omega) (nI - 1) m h1.2 hro, Nat.sub_self, pow_zero]
        by_cases hk : (k : ℕ) = startCol l (q * l + v) m - 1
        · simp [ecol, hk, h1, hro]
        · simp [ecol, hk]
    · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg (fun h => h1 ⟨h.1, h.2.1⟩), eval_zero]

/-- `c_s` の `η = 0` での値：通常区間の係数だけが残る。 -/
theorem cPoly_eval_zero (cord : ℕ → Fin K → ℂ) (s : ℕ) (k : Fin K) :
    (cPoly l v q K nI cord s k).eval 0 = if s < w0Of l v q K nI then cord s k else 0 := by
  unfold cPoly
  split_ifs with h1 h2
  · simp
  · rw [eval_pow, eval_X, zero_pow]; unfold ddPow; omega
  · simp

end Facts

end RectangularH3.DuetU2
