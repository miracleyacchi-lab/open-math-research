import DuetU2.ShiftBasis
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# 係数抽出の形式 `w_a` と恒等式（第6.15節、第8.28節）

相異なる評価点 `t_h`（`h < p`）、`H_0 = ∏_h (T - t_h)`、`P_s` を `H_0 / T^{p-s}` の多項式部分とする。
`w_{a,h}` を「値の列から補間多項式（次数 `p` 未満）の `P_a` 係数を読む線形形式」の成分とする
（`wForm`）。このとき `0 ≤ l ≤ a < p`、`s < p` で
  `Σ_h w_{a,h} t_h^l P_s(t_h) = 1_{s+l=a}`（`wForm_identity`）。
-/

namespace RectangularH3.DuetU2

open Polynomial Finset Lagrange

variable {F : Type*} [Field F] {p : ℕ} (t : Fin p → F)

/-- `H_0 = ∏_h (T - t_h)`。 -/
noncomputable def H0 : F[X] := nodal univ t

theorem H0_monic : (H0 t).Monic := nodal_monic

theorem H0_natDegree : (H0 t).natDegree = p := by
  rw [H0, natDegree_nodal, card_univ, Fintype.card_fin]

theorem mod_degree_lt (g : F[X]) : (g %ₘ H0 t) = 0 ∨ (g %ₘ H0 t).natDegree < p := by
  by_cases h0 : g %ₘ H0 t = 0
  · exact Or.inl h0
  · right
    have hne : H0 t ≠ 1 := by
      intro h1
      apply h0
      rw [h1, modByMonic_one]
    have := natDegree_modByMonic_lt g (H0_monic t) hne
    rwa [H0_natDegree] at this

theorem exists_coord (g : F[X]) : ∃ c : ℕ → F,
    g %ₘ H0 t = ∑ b ∈ range p, c b • Pb (H0 t) p b ∧ ∀ b, p ≤ b → c b = 0 :=
  expand_Pb (H0 t) p (H0_monic t) (H0_natDegree t) p le_rfl _ (mod_degree_lt t g)

/-- `g mod H_0` を `P_b` で展開したときの `P_a` の係数。 -/
noncomputable def coord (a : ℕ) (g : F[X]) : F := Classical.choose (exists_coord t g) a

theorem coord_spec (g : F[X]) :
    g %ₘ H0 t = ∑ b ∈ range p, coord t b g • Pb (H0 t) p b :=
  (Classical.choose_spec (exists_coord t g)).1

theorem coord_eq (g : F[X]) (c : ℕ → F) (h : g %ₘ H0 t = ∑ b ∈ range p, c b • Pb (H0 t) p b) :
    ∀ a, a < p → coord t a g = c a := by
  intro a ha
  have hz : ∑ b ∈ range p, (coord t b g - c b) • Pb (H0 t) p b = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← coord_spec, ← h, sub_self]
  exact sub_eq_zero.mp
    (Pb_coord_unique (H0 t) p (H0_monic t) (H0_natDegree t) p le_rfl _ hz a ha)

theorem coord_sum (y : Fin p → F) (g : Fin p → F[X]) :
    ∀ a, a < p → coord t a (∑ h, C (y h) * g h) = ∑ h, y h * coord t a (g h) := by
  refine coord_eq t _ (fun b => ∑ h, y h * coord t b (g h)) ?_
  have hlin : (∑ h, C (y h) * g h) %ₘ H0 t = ∑ h, y h • (g h %ₘ H0 t) := by
    have := map_sum (modByMonicHom (H0 t)) (fun h => y h • g h) Finset.univ
    simp only [modByMonicHom, LinearMap.coe_mk, AddHom.coe_mk, smul_modByMonic] at this
    simp only [C_mul']
    exact this
  rw [hlin]
  simp only [coord_spec, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem mod_mod (g : F[X]) : (g %ₘ H0 t) %ₘ H0 t = g %ₘ H0 t := by
  rw [modByMonic_eq_self_iff (H0_monic t)]
  exact degree_modByMonic_lt _ (H0_monic t)

/-- 補間の形式の成分 `w_{a,h}`。 -/
noncomputable def wForm (a : ℕ) (h : Fin p) : F := coord t a (Lagrange.basis univ t h)

variable (ht : Function.Injective t)

include ht in
/-- 評価値の補間多項式は `H_0` を法とした剰余。 -/
theorem interpolate_eq_mod (f : F[X]) :
    interpolate univ t (fun h => f.eval (t h)) = f %ₘ H0 t := by
  symm
  refine eq_interpolate_of_eval_eq (fun h => f.eval (t h)) ht.injOn ?_ (fun h _ => ?_)
  · rw [card_univ, Fintype.card_fin]
    rcases mod_degree_lt t f with h0 | hd
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    · exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hd)
  · conv_rhs => rw [← modByMonic_add_div f (H0 t)]
    rw [eval_add, eval_mul, H0, eval_nodal_at_node (mem_univ h), zero_mul, add_zero]

include ht in
/-- **第8.28節の恒等式** `Σ_h w_{a,h} t_h^l P_s(t_h) = 1_{s+l=a}`（`l ≤ a < p`、`s < p`）。 -/
theorem wForm_identity (s l a : ℕ) (hs : s < p) (hla : l ≤ a) (ha : a < p) :
    ∑ h, wForm t a h * (t h ^ l * (Pb (H0 t) p s).eval (t h)) = if s + l = a then 1 else 0 := by
  set f : F[X] := X ^ l * Pb (H0 t) p s with hf
  have hval : ∀ h, t h ^ l * (Pb (H0 t) p s).eval (t h) = f.eval (t h) := by
    intro h; rw [hf, eval_mul, eval_pow, eval_X]
  simp only [hval, wForm]
  simp only [mul_comm (coord t a _)]
  rw [← coord_sum t _ _ a ha]
  have hint : ∑ h, C (f.eval (t h)) * Lagrange.basis univ t h =
      interpolate univ t (fun h => f.eval (t h)) := by
    rw [interpolate_apply]
  rw [hint, interpolate_eq_mod t ht]
  obtain ⟨c, hc, hca⟩ := coeff_extraction (H0 t) p (H0_monic t) (H0_natDegree t) s l a hs hla ha
  rw [coord_eq t (f %ₘ H0 t) c (by rw [mod_mod]; exact hc) a ha, hca]

end RectangularH3.DuetU2
