import DuetU2.Main72
import DuetU2.Eta72

/-!
# 第8.41節：実際の行列 `T = Δ + η⁻¹ B` での (72) の次元

`T` は各指標 `a` に対角成分 `Δ a` を持ち、辺 `c → c + w` の色 `γ c` の成分で
`e_{(γ c, c)} ↦ η⁻¹ e_{(γ c, c + w)}` を足した行列。出力の行は `N T D₀^{b_j}`。
`η → 0` の極限（`η N T D₀^b → C₀`）と半連続性で、有限個を除く `η ≠ 0` について
解空間の次元は `count72` の評価以下（`conc72_bound`）。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix Polynomial

variable {k v w : ℕ}

/-- 辺の行き先の指標：座標 `t` に入る辺の始点 `(γ c, c)`、`c = t - w`。 -/
def edgeSrc (hw : w < v) (γ : Fin v → Fin (k + 1)) (t : Fin v) : Idx k v w :=
  Sum.inl (γ ((rot hw).symm t), (rot hw).symm t)

/-- 出力の行 `N T D₀^{b_j}`（`T = Δ + η⁻¹ B`）。 -/
noncomputable def OutN (hw : w < v) (α : Fin (k + 1) → ℂ) (αs : ℂ) (γ : Fin v → Fin (k + 1))
    (Δ : Idx k v w → ℂ) (η : ℂ) (b : ℕ → ℕ) (j : ℕ) (t : Fin v) : Idx k v w → ℂ :=
  fun a => ((if crd hw a = t then Δ a else 0) + (if a = edgeSrc hw γ t then η⁻¹ else 0)) *
    nd α αs a ^ b j

/-- `η N T D₀^{b_j}` を `η` の多項式として。 -/
noncomputable def OutNP (hw : w < v) (α : Fin (k + 1) → ℂ) (αs : ℂ) (γ : Fin v → Fin (k + 1))
    (Δ : Idx k v w → ℂ) (b : ℕ → ℕ) (j : ℕ) (t : Fin v) : Idx k v w → ℂ[X] :=
  fun a => C ((if crd hw a = t then Δ a else 0) * nd α αs a ^ b j) * X +
    C ((if a = edgeSrc hw γ t then 1 else 0) * nd α αs a ^ b j)

theorem OutNP_eval_zero (hw : w < v) (α : Fin (k + 1) → ℂ) (αs : ℂ) (γ : Fin v → Fin (k + 1))
    (Δ : Idx k v w → ℂ) (b : ℕ → ℕ) :
    (fun j t a => (OutNP hw α αs γ Δ b j t a).eval 0) =
      Orow hw γ (fun j t => α (γ ((rot hw).symm t)) ^ b j) := by
  funext j t a
  simp only [OutNP, eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add, Orow]
  by_cases h : a = edgeSrc hw γ t
  · rw [if_pos h, one_mul]
    rw [if_pos (show a = Sum.inl (γ ((rot hw).symm t), (rot hw).symm t) from h), h]; rfl
  · rw [if_neg h, zero_mul]
    rw [if_neg (show ¬ a = Sum.inl (γ ((rot hw).symm t), (rot hw).symm t) from h)]

theorem OutNP_eval (hw : w < v) (α : Fin (k + 1) → ℂ) (αs : ℂ) (γ : Fin v → Fin (k + 1))
    (Δ : Idx k v w → ℂ) (b : ℕ → ℕ) (η : ℂ) (hη : η ≠ 0) :
    (fun j t a => (OutNP hw α αs γ Δ b j t a).eval η) =
      fun j t a => η * OutN hw α αs γ Δ η b j t a := by
  funext j t a
  simp only [OutNP, OutN, eval_add, eval_mul, eval_C, eval_X]
  split_ifs <;> field_simp <;> ring

/-- **実際の `T` での (72) の次元評価。** -/
theorem conc72_bound (hw : w < v) (α : Fin (k + 1) → ℂ) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) (αs : ℂ) (hαs : ∀ i, α i ≠ αs) (hαs0 : αs ≠ 0)
    (γ : Fin v → Fin (k + 1)) (Δ : Idx k v w → ℂ)
    (S : ℕ) (b u : ℕ → ℕ) (hu0 : u 0 = 0) (hus : ∀ j, u (j + 1) = (u j + w) % v)
    (hb : ∀ j, j < S → b j = k + if v ≤ u j + w then 1 else 0) (T' : Finset ℂ) :
    ∃ η, η ∉ T' ∧ η ≠ 0 ∧
      finrank ℂ (Sol72 S (Arow hw α αs) (OutN hw α αs γ Δ η b) b) ≤
        u S + (k * v + w) - (b S + 1) * v := by
  have hB : ∀ j : Fin (S + 1), b j ≤ ∑ i ∈ range (S + 1), b i := fun j =>
    single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_range.mpr j.2)
  obtain ⟨η, h1, h2, h3⟩ := finrank_sol72_semicont _ (Arow hw α αs) (OutNP hw α αs γ Δ b) b hB T'
  refine ⟨η, h1, h2, ?_⟩
  rw [OutNP_eval_zero, OutNP_eval hw α αs γ Δ b η h2] at h3
  rw [finrank_sol72_smul (Arow hw α αs) (OutN hw α αs γ Δ η b) b η h2] at h3
  refine h3.trans (count72 hw α hα hα0 αs hαs hαs0 γ _ (fun j t => pow_ne_zero _ (hα0 _))
    S b u hu0 hus hb)

end RectangularH3.DuetU2
