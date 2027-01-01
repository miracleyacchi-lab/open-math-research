import DuetU2.SmallA

/-!
# 第8.40節：通常列と速度 `x⁴ - x`（P < 2l）

* 基本点の積 `H_0 = ∏_{j<p} (T - s_j)` を `ε` の多項式を係数とする多項式 `Hb` とし、
  `P_ν(s_h)` を `ε` の多項式 `PbE ν (s_h)` で表す（`PbE_eval`）。
* 通常列 `Y_h = f(s_h) + Σ_{ν ≥ o} c_ν P_ν(s_h)`（`f(x) = Σ_{ρ<o} x^ρ e_{K-o+ρ}`）を
  `ε` の多項式 `YP` で表し、`ε` での値が `Σ_ν P_ν(s_h) c_ν` に一致すること（`YP_eval`）、
  `ε = 0` で `f(τ_h)` になること（`YP_eval0`）。
* 速度 `v = s⁴ - s` の比は `divDiff 4 - 1`（`ratio_quartic`）。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Lagrange

variable {P p : ℕ} (hp : p ≤ P) (θ lam : Fin P → ℂ)

/-- 基本点の積（係数は `ε` の多項式）。 -/
noncomputable def Hb : (ℂ[X])[X] := nodal univ (fun j : Fin p => sP θ lam (Fin.castLE hp j))

/-- `P_ν(y)`（`ε` の多項式）。 -/
noncomputable def PbE (ν : ℕ) (y : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ range (ν + 1), (Hb hp θ lam).coeff (p - ν + i) * y ^ i

/-- `ε` での基本点。 -/
noncomputable def tbE (ε : ℂ) : Fin p → ℂ := fun j => (sP θ lam (Fin.castLE hp j)).eval ε

theorem Hb_map (ε : ℂ) : (Hb hp θ lam).map (evalRingHom ε) = H0 (tbE hp θ lam ε) := by
  simp only [Hb, H0, nodal_eq, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, tbE,
    coe_evalRingHom]

theorem PbE_eval (ε : ℂ) (ν : ℕ) (y : ℂ[X]) :
    (PbE hp θ lam ν y).eval ε = (Pb (H0 (tbE hp θ lam ε)) p ν).eval (y.eval ε) := by
  simp only [PbE, Pb, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X, ← Hb_map hp θ lam ε,
    coeff_map, coe_evalRingHom]

variable (b : ℕ → ℕ) (S o : ℕ)

/-- 通常多項式 `f(y) = Σ_{ρ<o} y^ρ e_{K-o+ρ}`。 -/
noncomputable def fP {K : ℕ} (y : ℂ[X]) : Fin K → ℂ[X] :=
  fun r => ∑ ρ ∈ range o, if (r : ℕ) = startP b S + b S + 2 - o + ρ then y ^ ρ else 0

/-- 通常列（`ε` の多項式）。 -/
noncomputable def YP {K : ℕ} (h : Fin P) : Fin K → ℂ[X] :=
  fun r => fP b S o (sP θ lam h) r +
    ∑ ν ∈ (range p).filter (fun ν => o ≤ ν), cP b S o ν r * PbE hp θ lam ν (sP θ lam h)

theorem cP_eval0 {K : ℕ} (a : ℕ) (r : Fin K) : (cP (K := K) b S o a r).eval 0 = 0 := by
  unfold cP
  split_ifs with h
  · have := Ee_ge_one (b := b) (S := S) (o := o) h.2.1
    simp [zero_pow (by omega : Ee b S o (a - (o + 2)) ≠ 0)]
  · simp

theorem YP_eval0 {K : ℕ} (h : Fin P) (r : Fin K) :
    (YP hp θ lam b S o h r).eval 0 =
      ∑ ρ ∈ range o, if (r : ℕ) = startP b S + b S + 2 - o + ρ then (θ h ^ 2) ^ ρ else 0 := by
  simp only [YP, fP, eval_add, eval_finsetSum, eval_mul, cP_eval0, zero_mul, sum_const_zero,
    add_zero]
  refine sum_congr rfl (fun ρ _ => ?_)
  split_ifs <;> simp [sP_eval0]

theorem YP_eval {K : ℕ} (hop : o ≤ p) (ε : ℂ) (cord : ℕ → Fin K → ℂ)
    (hcord : ∀ x : ℂ, ∑ s ∈ range o, (Pb (H0 (tbE hp θ lam ε)) p s).eval x • cord s =
      ∑ ρ ∈ range o, x ^ ρ • (ecol (startP b S + b S + 2 - o + ρ) : Fin K → ℂ))
    (h : Fin P) (r : Fin K) :
    (YP hp θ lam b S o h r).eval ε =
      Yat (tbE hp θ lam ε) (fun ν => if ν < o then cord ν else fun r => (cP b S o ν r).eval ε)
        ((sP θ lam h).eval ε) r := by
  classical
  simp only [Yat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← sum_filter_add_sum_filter_not (range p) (fun ν => ν < o)]
  have hlow : (range p).filter (fun ν => ν < o) = range o := by
    ext ν; simp only [mem_filter, mem_range]; omega
  rw [hlow]
  have hhigh : (range p).filter (fun ν => ¬ ν < o) = (range p).filter (fun ν => o ≤ ν) := by
    ext ν; simp only [mem_filter, mem_range]; omega
  rw [hhigh]
  simp only [YP, eval_add, eval_finsetSum, eval_mul, PbE_eval]
  congr 1
  · have := congrFun (hcord ((sP θ lam h).eval ε)) r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [sum_congr rfl (fun ν hν => by rw [if_pos (mem_range.mp hν)]), this]
    simp only [fP, eval_finsetSum]
    refine sum_congr rfl (fun ρ _ => ?_)
    simp only [ecol]
    split_ifs <;> simp
  · refine sum_congr rfl (fun ν hν => ?_)
    rw [if_neg (by simp only [mem_filter] at hν; omega)]
    ring

/-- 速度 `v = s⁴ - s`、対角に微分値 `4 s³ - 1` を入れた比。 -/
theorem ratio_quartic (s : Fin P → ℂ) (hs : Function.Injective s) (h j : Fin P) :
    ratio s (fun h => s h ^ 4 - s h) (fun h => 4 * s h ^ 3 - 1) h j = divDiff 4 (s j) (s h) - 1 := by
  unfold ratio divDiff
  by_cases hj : j = h
  · subst hj; simp
  · rw [if_neg hj, if_neg (fun e => hj (hs e))]
    have : s j - s h ≠ 0 := sub_ne_zero.mpr (fun e => hj (hs e))
    field_simp
    ring

end RectangularH3.DuetU2
