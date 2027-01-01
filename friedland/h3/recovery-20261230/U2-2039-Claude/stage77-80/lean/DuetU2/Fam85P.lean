import DuetU2.Fam85
import DuetU2.GroupLimit

/-!
# 二つの組の (69) の列族：切り詰めた階数の条件を一般の点で同時に課す

傾き `s`、速度 `v`、第二ベクトル `Y`、第三ベクトル `z`、係数空間の基底 `Wb` を変数とし、
`J` の列の分母 `s_j - s_h` を払った多項式の列を作る（`famColsP`）。傾きが相異なる点では、各列は
もとの列の非零倍なので階数は変わらない（`rank_evalP`）。

二つの組について、有限個の「`Y`、`z` を初めの `x_i`、`m_i` 座標に切り詰めたときの階数 `≥ J_i`」が
それぞれ何らかのデータで実現されるなら、傾きが相異なり係数の基底が独立な一つのデータで全てが同時に成り立つ
（`fam_generic_two`）。第8.58節の `J(x, l)` と第8.59節の `J(x, l-1)`、`J(x, l-2)` をまとめて課すのに使う。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Module Submodule

variable {σ : Type*}

/-- 有限個の非零多項式は共通の一点で全て消えない。 -/
theorem exists_eval_ne_zero_finset (fs : Finset (MvPolynomial σ ℂ)) (h : ∀ f ∈ fs, f ≠ 0) :
    ∃ x : σ → ℂ, ∀ f ∈ fs, MvPolynomial.eval x f ≠ 0 := by
  classical
  have hQ0 : ∏ f ∈ fs, f ≠ 0 := Finset.prod_ne_zero_iff.mpr h
  obtain ⟨x, hx⟩ : ∃ x : σ → ℂ, MvPolynomial.eval x (∏ f ∈ fs, f) ≠ 0 := by
    by_contra! hall
    exact hQ0 (MvPolynomial.funext (fun x => by rw [hall x, map_zero]))
  refine ⟨x, fun f hf => ?_⟩
  rw [map_prod] at hx
  exact (Finset.prod_ne_zero_iff.mp hx) f hf

/-- 一般の階数の条件を一つの非零多項式で表す。 -/
theorem minor_of_genericRankGE {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n (MvPolynomial σ ℂ)) {k : ℕ} (h : GenericRankGE M k) :
    ∃ f : MvPolynomial σ ℂ, f ≠ 0 ∧ ∀ x : σ → ℂ, MvPolynomial.eval x f ≠ 0 →
      k ≤ (M.map (MvPolynomial.eval x)).rank := by
  classical
  obtain ⟨r, c, hrc⟩ := h
  refine ⟨(M.submatrix r c).det, hrc, fun x hx => ?_⟩
  have : (M.map (MvPolynomial.eval x)).submatrix r c = (M.submatrix r c).map (MvPolynomial.eval x) := rfl
  have h2 := le_rank_of_det_submatrix_ne_zero (M.map (MvPolynomial.eval x)) r c
    (by rw [this, det_map_eval]; exact hx)
  simpa using h2

variable {p P K l d : ℕ}

/-- 分母の積。 -/
def denomS (s : Fin P → ℂ) (h : Fin P) : ℂ := ∏ j' ∈ univ.erase h, (s j' - s h)

theorem denomS_ne_zero (s : Fin P → ℂ) (hs : Function.Injective s) (h : Fin P) : denomS s h ≠ 0 := by
  unfold denomS
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hj).1 (hs e))

/-- 分母を払った比の多項式。 -/
noncomputable def coefP (sP vP : Fin P → MvPolynomial σ ℂ) (h j : Fin P) : MvPolynomial σ ℂ :=
  if j = h then 0 else (vP j - vP h) * ∏ j' ∈ (univ.erase h).erase j, (sP j' - sP h)

theorem eval_coefP (sP vP : Fin P → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hs : Function.Injective fun h => MvPolynomial.eval x (sP h)) (h j : Fin P) :
    MvPolynomial.eval x (coefP sP vP h j) =
      denomS (fun h => MvPolynomial.eval x (sP h)) h *
        ratio (fun h => MvPolynomial.eval x (sP h)) (fun h => MvPolynomial.eval x (vP h)) 0 h j := by
  unfold coefP ratio denomS
  by_cases hj : j = h
  · simp [hj]
  · rw [if_neg hj, if_neg hj, ← Finset.mul_prod_erase (univ.erase h) _ (Finset.mem_erase.mpr ⟨hj, mem_univ j⟩)]
    have hne : MvPolynomial.eval x (sP j) - MvPolynomial.eval x (sP h) ≠ 0 :=
      sub_ne_zero.mpr (fun e => hj (hs e))
    simp only [map_mul, map_sub, map_prod]
    field_simp

/-- 多項式の列（行は第二・第三座標の組）。 -/
noncomputable def famColsP (hp : p ≤ P) (sP vP : Fin P → MvPolynomial σ ℂ) (YP : Fin P → Fin K → MvPolynomial σ ℂ)
    (zP : Fin P → Fin l → MvPolynomial σ ℂ) (WP : Fin d → Fin p → MvPolynomial σ ℂ) :
    (Fin P ⊕ Fin P × Fin d) → Fin K × Fin l → MvPolynomial σ ℂ :=
  Sum.elim (fun h ab => YP h ab.1 * zP h ab.2)
    (fun hr ab => ∑ j : Fin p, WP hr.2 j * coefP sP vP hr.1 (Fin.castLE hp j) * YP (Fin.castLE hp j) ab.1 *
      zP hr.1 ab.2)

/-- 列の倍率。 -/
def colScale (s : Fin P → ℂ) : (Fin P ⊕ Fin P × Fin d) → ℂ :=
  Sum.elim (fun _ => 1) (fun hr => denomS s hr.1)

theorem colScale_ne_zero (s : Fin P → ℂ) (hs : Function.Injective s) (col : Fin P ⊕ Fin P × Fin d) :
    colScale s col ≠ 0 := by
  rcases col with h | ⟨h, r⟩
  · simp [colScale]
  · exact denomS_ne_zero s hs h

/-- 評価した多項式の列の値。 -/
noncomputable def evD {n : ℕ} (x : σ → ℂ) (f : Fin P → Fin n → MvPolynomial σ ℂ) : Fin P → Fin n → ℂ :=
  fun h a => MvPolynomial.eval x (f h a)

theorem eval_famColsP (hp : p ≤ P) (sP vP : Fin P → MvPolynomial σ ℂ) (YP : Fin P → Fin K → MvPolynomial σ ℂ)
    (zP : Fin P → Fin l → MvPolynomial σ ℂ) (WP : Fin d → Fin p → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hs : Function.Injective fun h => MvPolynomial.eval x (sP h)) (col : Fin P ⊕ Fin P × Fin d)
    (ab : Fin K × Fin l) :
    MvPolynomial.eval x (famColsP hp sP vP YP zP WP col ab) =
      colScale (fun h => MvPolynomial.eval x (sP h)) col *
        famCols hp (fun h => MvPolynomial.eval x (sP h)) (fun h => MvPolynomial.eval x (vP h))
          (evD x YP) (evD x zP) (evD x WP) col ab.1 ab.2 := by
  rcases col with h | ⟨h, r⟩
  · simp [famColsP, famCols, colScale, tensor, evD]
  · simp only [famColsP, famCols, colScale, Sum.elim_inr, tensor, map_sum, map_mul, eval_coefP sP vP x hs,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, evD]
    refine sum_congr rfl (fun j _ => by ring)

end RectangularH3.DuetU2
