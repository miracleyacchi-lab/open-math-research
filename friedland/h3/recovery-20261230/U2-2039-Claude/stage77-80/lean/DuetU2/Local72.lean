import DuetU2.Annihilator
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Complex.Basic

/-!
# 一座標ごとの Vandermonde 系（第8.42節）

第8.42節の区間の入出力は、`V` の座標ごとに独立な Vandermonde 系に分かれる。座標 `c` の上の
未知数は節点 `μ_x`（相異なる非零数）ごとの値 `ξ_x` で、条件は連続する指数 `i ∈ [i₀, i₀ + r)` について
`Σ_x μ_x^i ξ_x = 0`、および出力が零なら `ξ_γ = 0`。

* `vrow_zero`：`r` が節点数以上なら `ξ = 0`。
* `vrow_zero_unit`：`r + 1` が節点数以上で `ξ_γ = 0` なら `ξ = 0`。
* `vrow_unit_li`：`r < 節点数` なら `r` 本の行と単位行は一次独立。
-/

namespace RectangularH3.DuetU2

open Polynomial Finset Module Submodule Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 指数 `i` の Vandermonde 行。 -/
def vrow (μ : ι → ℂ) (i : ℕ) : ι → ℂ := fun x => μ x ^ i

omit [DecidableEq ι] in
/-- 多項式 `f` に対応する行の結合：`Σ_x μ_x^{i₀} f(μ_x) ξ_x = Σ_j f_j (vrow (i₀ + j) ⬝ ξ)`。 -/
theorem sum_poly_vrow (μ : ι → ℂ) (ξ : ι → ℂ) (i0 : ℕ) (f : ℂ[X]) :
    ∑ x, μ x ^ i0 * f.eval (μ x) * ξ x =
      ∑ j ∈ range (f.natDegree + 1), f.coeff j * (vrow μ (i0 + j) ⬝ᵥ ξ) := by
  simp only [vrow, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  rw [eval_eq_sum_range, mul_sum, sum_mul]
  exact sum_congr rfl (fun j _ => by rw [pow_add]; ring)

/-- `r` が節点数以上なら零。 -/
theorem vrow_zero (μ : ι → ℂ) (hμ : Function.Injective μ) (hμ0 : ∀ x, μ x ≠ 0) (i0 r : ℕ)
    (hr : Fintype.card ι ≤ r) (ξ : ι → ℂ) (h : ∀ i, i0 ≤ i → i < i0 + r → vrow μ i ⬝ᵥ ξ = 0) :
    ξ = 0 := by
  classical
  funext y
  -- y 以外で消えるラグランジュ基底
  let f : ℂ[X] := ∏ x ∈ univ.erase y, (X - C (μ x))
  have hfdeg : f.natDegree = Fintype.card ι - 1 := by
    rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C _)]
    simp [card_erase_of_mem (mem_univ y)]
  have hfy : f.eval (μ y) ≠ 0 := by
    rw [eval_prod, prod_ne_zero_iff]
    intro x hx
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun e => (mem_erase.mp hx).1 (hμ e).symm
  have hfx : ∀ x, x ≠ y → f.eval (μ x) = 0 := by
    intro x hx
    rw [eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨hx, mem_univ x⟩) (by simp)
  have key := sum_poly_vrow μ ξ i0 f
  have hR : ∑ j ∈ range (f.natDegree + 1), f.coeff j * (vrow μ (i0 + j) ⬝ᵥ ξ) = 0 := by
    refine sum_eq_zero (fun j hj => ?_)
    have := mem_range.mp hj
    have : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨y⟩
    rw [h (i0 + j) (by omega) (by omega), mul_zero]
  rw [hR] at key
  rw [sum_eq_single y (fun x _ hx => by rw [hfx x hx]; ring) (by simp)] at key
  rcases mul_eq_zero.mp key with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · rcases Nat.eq_zero_or_pos i0 with hi | hi
      · subst hi; simp at h2
      · exact absurd (pow_eq_zero_iff (by omega) |>.mp h2) (hμ0 y)
    · exact absurd h2 hfy
  · exact h1

/-- `r + 1` が節点数以上で `ξ_γ = 0` なら零。 -/
theorem vrow_zero_unit (μ : ι → ℂ) (hμ : Function.Injective μ) (hμ0 : ∀ x, μ x ≠ 0)
    (i0 r : ℕ) (γ : ι) (hr : Fintype.card ι ≤ r + 1) (ξ : ι → ℂ) (hγ : ξ γ = 0)
    (h : ∀ i, i0 ≤ i → i < i0 + r → vrow μ i ⬝ᵥ ξ = 0) : ξ = 0 := by
  classical
  funext y
  by_cases hyγ : y = γ
  · rw [hyγ, hγ]; rfl
  let f : ℂ[X] := ∏ x ∈ (univ.erase y).erase γ, (X - C (μ x))
  have hcard : ((univ.erase y).erase γ).card = Fintype.card ι - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hyγ, mem_univ γ⟩),
      card_erase_of_mem (mem_univ y), card_univ]; omega
  have hfdeg : f.natDegree = Fintype.card ι - 2 := by
    rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C _)]
    simp [hcard]
  have hfy : f.eval (μ y) ≠ 0 := by
    rw [eval_prod, prod_ne_zero_iff]
    intro x hx
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun e => (mem_erase.mp (mem_erase.mp hx).2).1 (hμ e).symm
  have hfx : ∀ x, x ≠ y → x ≠ γ → f.eval (μ x) = 0 := by
    intro x hx hxγ
    rw [eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨hxγ, mem_erase.mpr ⟨hx, mem_univ x⟩⟩) (by simp)
  have hcard2 : 2 ≤ Fintype.card ι := by
    have := Finset.card_le_univ ({y, γ} : Finset ι)
    rw [card_pair hyγ] at this; exact this
  have key := sum_poly_vrow μ ξ i0 f
  have hR : ∑ j ∈ range (f.natDegree + 1), f.coeff j * (vrow μ (i0 + j) ⬝ᵥ ξ) = 0 := by
    refine sum_eq_zero (fun j hj => ?_)
    have := mem_range.mp hj
    rw [h (i0 + j) (by omega) (by omega), mul_zero]
  rw [hR] at key
  rw [sum_eq_single y (fun x _ hx => by
    by_cases hxγ : x = γ
    · rw [hxγ, hγ, mul_zero]
    · rw [hfx x hx hxγ]; ring) (by simp)] at key
  rcases mul_eq_zero.mp key with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · rcases Nat.eq_zero_or_pos i0 with hi | hi
      · subst hi; simp at h2
      · exact absurd (pow_eq_zero_iff (by omega) |>.mp h2) (hμ0 y)
    · exact absurd h2 hfy
  · exact h1

/-- `r` 本の Vandermonde 行と単位行の一次独立性（`r < 節点数`）。 -/
theorem vrow_unit_li (μ : ι → ℂ) (hμ : Function.Injective μ) (hμ0 : ∀ x, μ x ≠ 0)
    (i0 r : ℕ) (γ : ι) (hr : r < Fintype.card ι) :
    LinearIndependent ℂ (Option.elim' (Pi.single γ (1 : ℂ))
      (fun j : Fin r => vrow μ (i0 + j))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- 多項式 f = Σ g_j X^j
  let f : ℂ[X] := ∑ j : Fin r, C (g (some j)) * X ^ (j : ℕ)
  have hfdeg : f.natDegree < r ∨ f = 0 := by
    by_cases hf : f = 0
    · exact Or.inr hf
    · left
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0; simp [f] at hf
      · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)) (Nat.sub_lt h0 one_pos)
        exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hval : ∀ x, μ x ^ i0 * f.eval (μ x) + g none * (if x = γ then 1 else 0) = 0 := by
    intro x
    have := congrFun hg x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [Fintype.sum_option] at this
    simp only [Option.elim', vrow, Pi.single_apply] at this
    simp only [f, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_sum]
    rw [add_comm]
    convert this using 2
    exact sum_congr rfl (fun j _ => by rw [pow_add]; ring)
  -- f は γ 以外の全節点で零
  have hroots : ∀ x, x ≠ γ → f.eval (μ x) = 0 := by
    intro x hx
    have := hval x
    rw [if_neg hx, mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (hμ0 x))
  have hf0 : f = 0 := by
    rcases hfdeg with hd | hd
    · by_contra hne
      have hsub : ((univ.erase γ).image μ) ⊆ f.roots.toFinset := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        rw [Multiset.mem_toFinset, mem_roots hne]
        exact hroots x (mem_erase.mp hx).1
      have h1 := card_le_card hsub
      rw [card_image_of_injective _ hμ, card_erase_of_mem (mem_univ γ), card_univ] at h1
      have h2 := (Multiset.toFinset_card_le f.roots).trans (card_roots' f)
      omega
    · exact hd
  have hgs : ∀ j : Fin r, g (some j) = 0 := by
    intro j
    have := congrArg (fun p => p.coeff (j : ℕ)) hf0
    simp only [f, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [sum_eq_single j (fun i _ hi => if_neg (fun e => hi (Fin.ext e.symm)))
      (by simp)] at this
    simpa using this
  intro o
  rcases o with _ | j
  · have := hval γ
    rw [hf0, eval_zero, mul_zero, zero_add, if_pos rfl, mul_one] at this
    exact this
  · exact hgs j

end RectangularH3.DuetU2
