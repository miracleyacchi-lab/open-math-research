import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Complex.Basic

/-! The actual (71) scaled rows of V24 §§8.40/8.61.  The numerator
is polynomial; only τ and lam (the nonzero eigenvalues) occur as
constant denominators.  No rank statement is read off merely from ε=0. -/
namespace RectangularH3.X2
open Polynomial

noncomputable def chainSlopeDelta0245 (lam t : ℂ) : ℂ[X] :=
  C (-1 / (3 * lam)) + C t * X

noncomputable def chainSlope0245 (τ lam t : ℂ) : ℂ[X] :=
  C τ + X * chainSlopeDelta0245 lam t

noncomputable def chainCubeNum0245 (τ lam t : ℂ) : ℂ[X] :=
  3 * (C τ)^2 * chainSlopeDelta0245 lam t +
    3 * C τ * X * (chainSlopeDelta0245 lam t)^2 +
    X^2 * (chainSlopeDelta0245 lam t)^3

theorem chain_cube_cleared_0245 (τ lam t : ℂ) (hτ : τ^3 = 1) :
    (chainSlope0245 τ lam t)^3 - 1 = X * chainCubeNum0245 τ lam t := by
  have hC : (C τ)^3 = 1 := by rw [← map_pow,hτ,map_one]
  unfold chainSlope0245 chainCubeNum0245
  calc
    _ = (C τ)^3 - 1 + X * (3 * (C τ)^2 * chainSlopeDelta0245 lam t +
          3 * C τ * X * (chainSlopeDelta0245 lam t)^2 +
          X^2 * (chainSlopeDelta0245 lam t)^3) := by ring
    _ = _ := by rw [hC,sub_self,zero_add]

theorem chain_cube_constant_0245 (τ lam t : ℂ) (hLam : lam ≠ 0) :
    (chainCubeNum0245 τ lam t).eval 0 = -(τ^2) / lam := by
  simp [chainCubeNum0245, chainSlopeDelta0245]
  field_simp

/-- Normalize one literal Horner row by the actual monomial scale
ε^(e+1) τ². B,C,D are the predecessor coefficients after their common
factor is removed. Vanishing or extra ε-factors encode short or empty
links; no such assumptions are made by the identity itself. -/
noncomputable def normalizedChainRow0245
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ lam t ε : ℂ) (A B C D : V) : V :=
  ((chainCubeNum0245 τ lam t).eval ε / τ^2) • A +
    ((chainSlope0245 τ lam t).eval ε ^ 2 / τ^2) • B +
    ((chainSlope0245 τ lam t).eval ε / τ^2) • C +
    ((τ^2)⁻¹ : ℂ) • D

theorem literal_chain_row_factor_0245
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ lam t ε : ℂ) (hτ : τ^3 = 1) (e : ℕ) (A B C D : V) :
    let s := (chainSlope0245 τ lam t).eval ε
    (s^3-1) • (ε^e • A) + s^2 • (ε^(e+1) • B) +
      s • (ε^(e+1) • C) + ε^(e+1) • D =
      (ε^(e+1)*τ^2) • normalizedChainRow0245 τ lam t ε A B C D := by
  dsimp only
  have hτn : τ ≠ 0 := by intro h; simp [h] at hτ
  have hτ2 : τ^2 ≠ 0 := pow_ne_zero 2 hτn
  let s := (chainSlope0245 τ lam t).eval ε
  let n := (chainCubeNum0245 τ lam t).eval ε
  have hcube : s^3-1 = ε * n := by
    have h := congrArg (Polynomial.eval ε) (chain_cube_cleared_0245 τ lam t hτ)
    simpa [s,n] using h
  have hscale (u : ℂ) : (ε^(e+1)*τ^2) * (u/τ^2) = ε^(e+1) * u := by
    rw [mul_assoc, ←mul_div_assoc, mul_div_cancel_left₀ _ hτ2]
  have hA : (s^3-1) * ε^e = (ε^(e+1)*τ^2) * (n/τ^2) := by
    rw [hcube,hscale,pow_succ]
    ring
  have hB : s^2 * ε^(e+1) = (ε^(e+1)*τ^2) * (s^2/τ^2) := by
    rw [hscale,mul_comm]
  have hC : s * ε^(e+1) = (ε^(e+1)*τ^2) * (s/τ^2) := by
    rw [hscale,mul_comm]
  have hD : ε^(e+1) = (ε^(e+1)*τ^2) * ((τ^2)⁻¹ : ℂ) := by
    rw [mul_assoc,mul_inv_cancel₀ hτ2,mul_one]
  change (s^3-1) • (ε^e • A) + s^2 • (ε^(e+1) • B) +
    s • (ε^(e+1) • C) + ε^(e+1) • D = _
  simp only [normalizedChainRow0245,smul_add,smul_smul]
  have hDsmul := congrArg (fun u : ℂ => u • D) hD
  rw [hA,hB,hC,hDsmul]

theorem normalized_chain_row_origin_0245
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ lam t : ℂ) (hτ : τ^3 = 1) (hLam : lam ≠ 0) (A B C D : V) :
    normalizedChainRow0245 τ lam t 0 A B C D =
      (-lam⁻¹ : ℂ) • A + B + τ⁻¹ • C + ((τ^2)⁻¹ : ℂ) • D := by
  have hτn : τ ≠ 0 := by intro h; simp [h] at hτ
  have hτ2 : τ^2 ≠ 0 := pow_ne_zero 2 hτn
  have hs : (chainSlope0245 τ lam t).eval 0 = τ := by simp [chainSlope0245]
  have hA : (-(τ^2)/lam) / τ^2 = -lam⁻¹ := by
    rw [neg_div,neg_div,div_right_comm,div_self hτ2,one_div]
  have hB : τ^2 / τ^2 = 1 := div_self hτ2
  have hC : τ / τ^2 = τ⁻¹ := by
    rw [pow_two,div_mul_eq_div_div,div_self hτn,one_div]
  simp only [normalizedChainRow0245,hs,chain_cube_constant_0245 τ lam t hLam,hA,hB,hC,one_smul]

#print axioms chain_cube_cleared_0245
#print axioms literal_chain_row_factor_0245
#print axioms normalized_chain_row_origin_0245
end RectangularH3.X2
