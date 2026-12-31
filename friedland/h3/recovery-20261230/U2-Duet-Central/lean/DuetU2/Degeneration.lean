import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Complex.Basic

/-!
# 退化・極限の議論を多項式と非零小行列式で置き換える枠組み

第24版第8章（第8.37〜8.43節、補題8.5、補題8.7、補遺〜補遺九）では
「ε, η → 0 の極限でこの次元なら、非零小行列式で η、次に ε を非零に戻せる」
という議論を繰り返し使う。ここでは極限を一切使わず、次の代数的事実で置き換える。

* 行と列を変数 `X` の冪で割った行列 `N` の `X = 0` での行列式が非零なら、
  元の行列 `M` の行列式は非零多項式である（`det_ne_zero_of_limit`）。
* 非零多項式は、任意の有限集合を避けた点で値が非零（`exists_eval_ne_zero_avoid`）。
  有限個の条件を同時に満たす点もとれる（`exists_common_nonroot`）。
* 二段の極限（まず η、次に ε）は係数環を `K[X]` とした同じ補題を二回使えばよい
  （`det_ne_zero_of_two_step_limit`, `exists_two_step_point`）。
* 正方小行列式が非零なら階数はその大きさ以上（`le_rank_of_det_submatrix_ne_zero`）。

いずれも Mathlib のみに依存し、sorry・追加公理・native_decide を使わない。
-/

namespace RectangularH3.DuetU2

open Polynomial Matrix

section Field

variable {K : Type*} [Field K] [Infinite K]

/-- 非零多項式は任意の有限集合 `S` の外の点で非零値をとる。 -/
theorem exists_eval_ne_zero_avoid (p : K[X]) (hp : p ≠ 0) (S : Finset K) :
    ∃ x, x ∉ S ∧ p.eval x ≠ 0 := by
  by_contra! h
  apply hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.Infinite.mono (fun x hx => ?_) (Set.Finite.infinite_compl S.finite_toSet)
  exact h x hx

/-- 有限個の非零多項式は、有限集合 `S` の外の共通の点で全て非零値をとる
（論文の「一位置ごとの非消滅条件を掛ければ全位置で成立する」）。 -/
theorem exists_common_nonroot {ι : Type*} (s : Finset ι) (p : ι → K[X])
    (hp : ∀ i ∈ s, p i ≠ 0) (S : Finset K) :
    ∃ x, x ∉ S ∧ ∀ i ∈ s, (p i).eval x ≠ 0 := by
  have hq : (∏ i ∈ s, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  obtain ⟨x, hxS, hx⟩ := exists_eval_ne_zero_avoid _ hq S
  refine ⟨x, hxS, fun i hi => ?_⟩
  rw [Polynomial.eval_prod] at hx
  exact (Finset.prod_ne_zero_iff.mp hx) i hi

/-- 零でない点で非零値をとる版（`ε ≠ 0` に戻す操作）。 -/
theorem exists_ne_zero_eval_ne_zero (p : K[X]) (hp : p ≠ 0) (S : Finset K) :
    ∃ x, x ∉ S ∧ x ≠ 0 ∧ p.eval x ≠ 0 := by
  classical
  obtain ⟨x, hx, hpx⟩ := exists_eval_ne_zero_avoid p hp (insert 0 S)
  refine ⟨x, fun h => hx (Finset.mem_insert_of_mem h), fun h => hx ?_, hpx⟩
  rw [h]; exact Finset.mem_insert_self 0 S

end Field

section Domain

variable {A : Type*} [CommRing A] [IsDomain A]

/-- 最低次の項：`p = X^k * q` で `q(0) ≠ 0` なら `p ≠ 0`。 -/
theorem ne_zero_of_eq_X_pow_mul {p q : A[X]} {k : ℕ} (h : p = X ^ k * q)
    (hq : q.eval 0 ≠ 0) : p ≠ 0 := by
  rw [h]
  refine mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun hq0 => hq ?_)
  rw [hq0, eval_zero]

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [IsDomain A] in
/-- 行を `X^(α i)`、列を `X^(β j)` で割った行列 `N` を考える。
`M i j = X^(α i + β j) * N i j` なら `det M = X^(Σα + Σβ) * det N`。 -/
theorem det_eq_of_scaled (M N : Matrix n n A[X]) (α β : n → ℕ)
    (hMN : ∀ i j, M i j = X ^ (α i + β j) * N i j) :
    M.det = X ^ (∑ i, α i + ∑ j, β j) * N.det := by
  have hM : M = diagonal (fun i => (X : A[X]) ^ α i) * N * diagonal (fun j => X ^ β j) := by
    refine Matrix.ext fun i j => ?_
    rw [mul_diagonal, diagonal_mul, hMN, pow_add]
    ring
  rw [hM, det_mul, det_mul, det_diagonal, det_diagonal,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, pow_add]
  ring

/-- **極限を使わない退化補題。** 行と列を `X` の冪で割った行列の `X = 0` での値
（論文の「極限の行列」）の行列式が非零なら、元の行列の行列式は非零多項式である。 -/
theorem det_ne_zero_of_limit (M N : Matrix n n A[X]) (α β : n → ℕ)
    (hMN : ∀ i j, M i j = X ^ (α i + β j) * N i j)
    (h0 : (N.map (eval 0)).det ≠ 0) : M.det ≠ 0 := by
  refine ne_zero_of_eq_X_pow_mul (det_eq_of_scaled M N α β hMN) ?_
  have := (Polynomial.evalRingHom (0 : A)).map_det N
  rw [coe_evalRingHom] at this
  rw [this]
  exact h0

/-- 二段の退化（まず外側の変数 `η`、次に内側の変数 `ε`）。
`M` の成分は `(K[ε])[η]`。外側で割った `N` の `η = 0` での値 `N₀`（成分は `K[ε]`）を、
さらに内側で割った `N₁` の `ε = 0` での行列式が非零なら、`det M ≠ 0`。 -/
theorem det_ne_zero_of_two_step_limit (M N : Matrix n n A[X][X]) (α β : n → ℕ)
    (hMN : ∀ i j, M i j = X ^ (α i + β j) * N i j)
    (N₁ : Matrix n n A[X]) (γ δ : n → ℕ)
    (hN : ∀ i j, (N i j).eval 0 = X ^ (γ i + δ j) * N₁ i j)
    (h0 : (N₁.map (eval 0)).det ≠ 0) : M.det ≠ 0 := by
  refine det_ne_zero_of_limit M N α β hMN ?_
  exact det_ne_zero_of_limit (N.map (eval 0)) N₁ γ δ (fun i j => by simpa using hN i j) h0

end Domain

section Points

variable {K : Type*} [Field K] [Infinite K]

/-- 二変数の非零多項式は、内側 `ε`・外側 `η` ともに有限集合を避け、かつ零でない点で
非零値をとる。 -/
theorem exists_two_step_point (P : K[X][X]) (hP : P ≠ 0) (S : Finset K) :
    ∃ ε η, ε ∉ S ∧ ε ≠ 0 ∧ η ∉ S ∧ η ≠ 0 ∧
      ((P.map (Polynomial.evalRingHom ε)).eval η) ≠ 0 := by
  have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  obtain ⟨ε, hεS, hε0, hεl⟩ := exists_ne_zero_eval_ne_zero _ hl S
  have hmap : P.map (Polynomial.evalRingHom ε) ≠ 0 := by
    intro h
    apply hεl
    have := congrArg (fun q => q.coeff P.natDegree) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, coe_evalRingHom] at this
    exact this
  obtain ⟨η, hηS, hη0, hη⟩ := exists_ne_zero_eval_ne_zero _ hmap S
  exact ⟨ε, η, hεS, hε0, hηS, hη0, hη⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- 一段の退化から、零でない具体的な `ε` で行列式が非零になる点を得る。 -/
theorem exists_det_ne_zero_of_limit (M N : Matrix n n K[X]) (α β : n → ℕ)
    (hMN : ∀ i j, M i j = X ^ (α i + β j) * N i j)
    (h0 : (N.map (eval 0)).det ≠ 0) (S : Finset K) :
    ∃ ε, ε ∉ S ∧ ε ≠ 0 ∧ (M.map (eval ε)).det ≠ 0 := by
  obtain ⟨ε, h1, h2, h3⟩ :=
    exists_ne_zero_eval_ne_zero _ (det_ne_zero_of_limit M N α β hMN h0) S
  refine ⟨ε, h1, h2, ?_⟩
  have := (Polynomial.evalRingHom ε).map_det M
  rw [coe_evalRingHom] at this
  rw [this] at h3
  exact h3

/-- 二段の退化から、零でない具体的な `ε, η` で行列式が非零になる点を得る
（論文の「非零小行列式で η、次に ε を非零に戻せる」）。 -/
theorem exists_det_ne_zero_of_two_step_limit (M N : Matrix n n K[X][X]) (α β : n → ℕ)
    (hMN : ∀ i j, M i j = X ^ (α i + β j) * N i j)
    (N₁ : Matrix n n K[X]) (γ δ : n → ℕ)
    (hN : ∀ i j, (N i j).eval 0 = X ^ (γ i + δ j) * N₁ i j)
    (h0 : (N₁.map (eval 0)).det ≠ 0) (S : Finset K) :
    ∃ ε η, ε ∉ S ∧ ε ≠ 0 ∧ η ∉ S ∧ η ≠ 0 ∧
      (M.map (fun p => (p.map (Polynomial.evalRingHom ε)).eval η)).det ≠ 0 := by
  obtain ⟨ε, η, h1, h2, h3, h4, h5⟩ :=
    exists_two_step_point _ (det_ne_zero_of_two_step_limit M N α β hMN N₁ γ δ hN h0) S
  refine ⟨ε, η, h1, h2, h3, h4, ?_⟩
  let f : K[X][X] →+* K := (Polynomial.evalRingHom η).comp
    (Polynomial.mapRingHom (Polynomial.evalRingHom ε))
  have hf := f.map_det M
  have : M.map (fun p => (p.map (Polynomial.evalRingHom ε)).eval η) = f.mapMatrix M := by
    refine Matrix.ext fun i j => ?_; rfl
  rw [this, ← hf]
  exact h5

end Points

section Rank

variable {K : Type*} [Field K]

/-- 正方小行列式が非零なら、階数はその大きさ以上。 -/
theorem le_rank_of_det_submatrix_ne_zero {m n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] (A : Matrix m n K) (r : k → m) (c : k → n)
    (h : (A.submatrix r c).det ≠ 0) : Fintype.card k ≤ A.rank := by
  have hu : IsUnit (A.submatrix r c) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  rw [← Matrix.rank_of_isUnit _ hu]
  exact Matrix.rank_submatrix_le A r c

variable [Infinite K]

/-- **一般階数の下界。** 多項式成分の行列 `M` の正方小行列（行 `r`、列 `c`）について、
冪で割った極限の行列式が非零なら、有限集合を避けた零でない `ε` で階数は `card k` 以上。 -/
theorem exists_rank_ge_of_limit {m n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (M : Matrix m n K[X]) (r : k → m) (c : k → n) (N : Matrix k k K[X]) (α β : k → ℕ)
    (hMN : ∀ i j, M (r i) (c j) = X ^ (α i + β j) * N i j)
    (h0 : (N.map (eval 0)).det ≠ 0) (S : Finset K) :
    ∃ ε, ε ∉ S ∧ ε ≠ 0 ∧ Fintype.card k ≤ (M.map (eval ε)).rank := by
  obtain ⟨ε, h1, h2, h3⟩ :=
    exists_det_ne_zero_of_limit (M.submatrix r c) N α β (fun i j => hMN i j) h0 S
  exact ⟨ε, h1, h2, le_rank_of_det_submatrix_ne_zero _ r c h3⟩

/-- 有限個の位置（添字 `ι`）ごとに非零小行列式の条件があれば、全ての位置で同時に
階数の下界を満たす零でない `ε` が存在する。 -/
theorem exists_rank_ge_simultaneous {ι : Type*} (s : Finset ι)
    {m n : ι → Type*} [∀ i, Fintype (n i)] {k : ι → Type*} [∀ i, Fintype (k i)]
    [∀ i, DecidableEq (k i)]
    (M : ∀ i, Matrix (m i) (n i) K[X]) (r : ∀ i, k i → m i) (c : ∀ i, k i → n i)
    (hdet : ∀ i ∈ s, ((M i).submatrix (r i) (c i)).det ≠ 0) (S : Finset K) :
    ∃ ε, ε ∉ S ∧ ε ≠ 0 ∧ ∀ i ∈ s, Fintype.card (k i) ≤ ((M i).map (eval ε)).rank := by
  classical
  obtain ⟨ε, h1, h2⟩ := exists_common_nonroot s (fun i => ((M i).submatrix (r i) (c i)).det)
    hdet (insert 0 S)
  refine ⟨ε, fun h => h1 (Finset.mem_insert_of_mem h),
    fun h => h1 (by rw [h]; exact Finset.mem_insert_self 0 S), fun i hi => ?_⟩
  refine le_rank_of_det_submatrix_ne_zero _ (r i) (c i) ?_
  have := (Polynomial.evalRingHom ε).map_det ((M i).submatrix (r i) (c i))
  rw [coe_evalRingHom] at this
  have h := h2 i hi
  rw [this] at h
  exact h

end Rank

instance : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective

/-- 複素数での具体形（`GridBase.lean` の `grid_of_complex` に渡す前段）。 -/
theorem complex_exists_det_ne_zero_of_two_step_limit {n : Type*} [Fintype n] [DecidableEq n]
    (M N : Matrix n n ℂ[X][X]) (α β : n → ℕ)
    (hMN : ∀ i j, M i j = X ^ (α i + β j) * N i j)
    (N₁ : Matrix n n ℂ[X]) (γ δ : n → ℕ)
    (hN : ∀ i j, (N i j).eval 0 = X ^ (γ i + δ j) * N₁ i j)
    (h0 : (N₁.map (eval 0)).det ≠ 0) (S : Finset ℂ) :
    ∃ ε η : ℂ, ε ∉ S ∧ ε ≠ 0 ∧ η ∉ S ∧ η ≠ 0 ∧
      (M.map (fun p => (p.map (Polynomial.evalRingHom ε)).eval η)).det ≠ 0 :=
  exists_det_ne_zero_of_two_step_limit M N α β hMN N₁ γ δ hN h0 S

end RectangularH3.DuetU2
