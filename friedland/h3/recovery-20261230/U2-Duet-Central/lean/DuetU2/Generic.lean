import DuetU2.Degeneration
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# 「一般の階数」の代数的な扱い

論文の「一般の階数が k 以上」を、多変数多項式成分の行列の k 次小行列式が非零多項式である
こととして扱う（`GenericRankGE`）。

* 階数 k 以上なら非零の k 次小行列式がある（`exists_minor_of_le_rank`）。
* 一点で階数 k 以上なら一般の階数は k 以上（`genericRankGE_of_point`）。
  論文が証明の中で特別な値（例：補題8.5 の `v_j = s_j`）を選ぶ操作はこれで正当化される。
* 有限個の一般条件は、共通の一点で同時に成り立つ（`exists_point_of_genericRankGE`）。
  論文の「各条件の非消滅を掛ければ全てで成立する」に当たる。
-/

namespace RectangularH3.DuetU2

open Matrix Module

variable {K : Type*} [Field K]

/-- 階数が `k` 以上なら、一次独立な `k` 本の列を選べる。 -/
theorem exists_cols_of_le_rank {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K)
    {k : ℕ} (hk : k ≤ A.rank) : ∃ c : Fin k → n, LinearIndependent K (fun i => A.col (c i)) := by
  rw [rank_eq_finrank_span_cols] at hk
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
  choose c hc using hf
  refine ⟨fun i => c (Fin.castLE hk i), ?_⟩
  have : (fun i : Fin k => A.col (c (Fin.castLE hk i))) = f ∘ Fin.castLE hk := by
    funext i; exact hc _
  rw [this]
  exact hli.comp _ (Fin.castLE_injective hk)

/-- 階数が `k` 以上なら、非零の `k` 次正方小行列式がある。 -/
theorem exists_minor_of_le_rank {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K)
    {k : ℕ} (hk : k ≤ A.rank) : ∃ r : Fin k → m, ∃ c : Fin k → n, (A.submatrix r c).det ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_cols_of_le_rank A hk
  set B := A.submatrix id c with hBdef
  have hB : B.rank = k := by
    rw [rank_eq_finrank_span_cols]
    have : B.col = fun i => A.col (c i) := by funext i j; rfl
    rw [this, finrank_span_eq_card hc, Fintype.card_fin]
  have hBt : k ≤ Bᵀ.rank := by rw [rank_transpose, hB]
  obtain ⟨r, hr⟩ := exists_cols_of_le_rank Bᵀ hBt
  refine ⟨r, c, ?_⟩
  have hD : IsUnit (Bᵀ.submatrix id r) := by
    rw [← linearIndependent_cols_iff_isUnit]
    have : (Bᵀ.submatrix id r).col = fun j => Bᵀ.col (r j) := by funext j i; rfl
    rw [this]; exact hr
  have : Bᵀ.submatrix id r = (A.submatrix r c)ᵀ := by
    refine Matrix.ext fun i j => ?_; rfl
  rw [this, isUnit_iff_isUnit_det, det_transpose, isUnit_iff_ne_zero] at hD
  exact hD

/-- 階数の下界と非零小行列式は同値。 -/
theorem le_rank_iff_exists_minor {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K)
    (k : ℕ) : k ≤ A.rank ↔ ∃ r : Fin k → m, ∃ c : Fin k → n, (A.submatrix r c).det ≠ 0 := by
  refine ⟨exists_minor_of_le_rank A, fun ⟨r, c, h⟩ => ?_⟩
  simpa using le_rank_of_det_submatrix_ne_zero A r c h

variable {σ : Type*}

/-- 一般の階数が `k` 以上：`k` 次小行列式で非零多項式になるものがある。 -/
def GenericRankGE {m n : Type*} (M : Matrix m n (MvPolynomial σ K)) (k : ℕ) : Prop :=
  ∃ r : Fin k → m, ∃ c : Fin k → n, (M.submatrix r c).det ≠ 0

theorem det_map_eval {k : Type*} [Fintype k] [DecidableEq k]
    (N : Matrix k k (MvPolynomial σ K)) (x : σ → K) :
    (N.map (MvPolynomial.eval x)).det = MvPolynomial.eval x N.det := by
  rw [(MvPolynomial.eval x).map_det N]; rfl

/-- 一点で階数 `k` 以上なら一般の階数は `k` 以上。 -/
theorem genericRankGE_of_point {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n (MvPolynomial σ K)) (x : σ → K) {k : ℕ}
    (h : k ≤ (M.map (MvPolynomial.eval x)).rank) : GenericRankGE M k := by
  obtain ⟨r, c, hrc⟩ := exists_minor_of_le_rank _ h
  refine ⟨r, c, fun h0 => hrc ?_⟩
  have : (M.map (MvPolynomial.eval x)).submatrix r c = (M.submatrix r c).map (MvPolynomial.eval x) := rfl
  rw [this, det_map_eval, h0, map_zero]

/-- 有限個の一般階数条件は共通の一点で同時に成立する。 -/
theorem exists_point_of_genericRankGE [Infinite K] {ι : Type*} (s : Finset ι)
    {m n : ι → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (M : ∀ i, Matrix (m i) (n i) (MvPolynomial σ K)) (k : ι → ℕ)
    (h : ∀ i ∈ s, GenericRankGE (M i) (k i)) :
    ∃ x : σ → K, ∀ i ∈ s, k i ≤ ((M i).map (MvPolynomial.eval x)).rank := by
  classical
  choose r c hrc using fun i : s => h i i.2
  set Q := ∏ i : s, ((M i).submatrix (r i) (c i)).det with hQ
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hrc i)
  obtain ⟨x, hx⟩ : ∃ x : σ → K, MvPolynomial.eval x Q ≠ 0 := by
    by_contra! hall
    exact hQ0 (MvPolynomial.funext (fun x => by rw [hall x, map_zero]))
  refine ⟨x, fun i hi => ?_⟩
  rw [hQ, map_prod] at hx
  have hi' := (Finset.prod_ne_zero_iff.mp hx) ⟨i, hi⟩ (Finset.mem_univ _)
  have : ((M i).map (MvPolynomial.eval x)).submatrix (r ⟨i, hi⟩) (c ⟨i, hi⟩) =
      ((M i).submatrix (r ⟨i, hi⟩) (c ⟨i, hi⟩)).map (MvPolynomial.eval x) := rfl
  have h2 := le_rank_of_det_submatrix_ne_zero ((M i).map (MvPolynomial.eval x))
    (r ⟨i, hi⟩) (c ⟨i, hi⟩) (by rw [this, det_map_eval]; exact hi')
  simpa using h2

end RectangularH3.DuetU2
