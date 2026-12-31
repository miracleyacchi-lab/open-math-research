import DuetU2.Factorization

/-!
# 最高次係数による次数の評価（第6.12節末、第8.27節）

`S` を「各基底を非零倍して添字を置換で送る」行列、`D(T) = diag(T^{e_j})`（`e_j ≥ 1`）とし、
`M(T) = I + S D(T)` と置く（第6.12節・第8.26節の `J(T)` は `e_j ∈ {q, q+1}`、置換は `v` だけの巡回）。
`f = M g` で `f` の全成分の次数が `N` 未満なら、各 `j` で `deg g_j + e_j < N`
（「各列の最高次係数は独立だから」）。特に `N ≤ min e_j`（幅 `q` 以下）なら `g = 0`、従って `f = 0`。
-/

namespace RectangularH3.DuetU2

open Polynomial Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- 単項置換行列：`S (π j) j = β j`、他は零。 -/
def monomialMatrix (π : Equiv.Perm n) (β : n → K) : Matrix n n K :=
  Matrix.of fun i j => if i = π j then β j else 0

/-- `M(T) = I + S diag(T^{e_j})`。 -/
noncomputable def stripMatrix (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) : Matrix n n K[X] :=
  1 + (monomialMatrix π β).map C * diagonal (fun j => (X : K[X]) ^ e j)

theorem stripMatrix_mulVec_apply (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) (g : n → K[X])
    (i : n) :
    (stripMatrix π β e *ᵥ g) i = g i + C (β (π.symm i)) * X ^ e (π.symm i) * g (π.symm i) := by
  simp only [stripMatrix, add_mulVec, one_mulVec, Pi.add_apply, ← mulVec_mulVec]
  congr 1
  simp only [mulVec, dotProduct, monomialMatrix, map_apply, of_apply, diagonal_apply]
  rw [Finset.sum_eq_single (π.symm i)]
  · simp only [Equiv.apply_symm_apply, if_true]
    rw [Finset.sum_eq_single (π.symm i)]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    have : i ≠ π b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **次数の評価。** `f = M g`、`f` の全成分の次数が `N` 未満なら、`m + e_j ≥ N` の係数
`coeff (g j) m` は全て零。 -/
theorem coeff_eq_zero_of_strip (π : Equiv.Perm n) (β : n → K) (hβ : ∀ j, β j ≠ 0)
    (e : n → ℕ) (he : ∀ j, 1 ≤ e j) (g : n → K[X]) (N : ℕ)
    (hf : ∀ i m, N ≤ m → ((stripMatrix π β e *ᵥ g) i).coeff m = 0) :
    ∀ j m, N ≤ m + e j → (g j).coeff m = 0 := by
  classical
  -- 各成分の「ずらした次数」
  let E : n → ℕ := fun j => if g j = 0 then 0 else (g j).natDegree + e j
  by_cases hn : (Finset.univ : Finset n).Nonempty
  swap
  · intro j; exact absurd ⟨j, Finset.mem_univ j⟩ hn
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ E hn
  by_cases hsmall : E j₀ < N
  · intro j m hm
    by_cases hg : g j = 0
    · rw [hg, coeff_zero]
    · have hEj : E j = (g j).natDegree + e j := if_neg hg
      have := hj₀ j (Finset.mem_univ j)
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · replace hsmall : N ≤ E j₀ := Nat.le_of_not_lt hsmall
    by_cases hg0 : g j₀ = 0
    · have hE0 : E j₀ = 0 := if_pos hg0
      have hall : ∀ j, g j = 0 := by
        intro j
        by_contra hgj
        have := hj₀ j (Finset.mem_univ j)
        have hEj : E j = (g j).natDegree + e j := if_neg hgj
        have := he j
        omega
      intro j m _
      rw [hall j, coeff_zero]
    exfalso
    have hEj₀ : E j₀ = (g j₀).natDegree + e j₀ := if_neg hg0
    set i := π j₀ with hi
    have key := hf i (E j₀) hsmall
    rw [stripMatrix_mulVec_apply, Equiv.symm_apply_apply, coeff_add] at key
    have h1 : (g i).coeff (E j₀) = 0 := by
      by_cases hgi : g i = 0
      · rw [hgi, coeff_zero]
      · have := hj₀ i (Finset.mem_univ i)
        have hEi : E i = (g i).natDegree + e i := if_neg hgi
        have := he i
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h1, zero_add, mul_assoc, coeff_C_mul, hEj₀, mul_comm (X ^ e j₀), coeff_mul_X_pow] at key
    exact (mul_ne_zero (hβ j₀) (leadingCoeff_ne_zero.mpr hg0)) key

/-- 幅 `N ≤ min e_j` なら `g = 0`（「幅 q 以下の区間はすべての係数を零にする」）。 -/
theorem eq_zero_of_strip_short (π : Equiv.Perm n) (β : n → K) (hβ : ∀ j, β j ≠ 0)
    (e : n → ℕ) (he : ∀ j, 1 ≤ e j) (g : n → K[X]) (N : ℕ) (hN : ∀ j, N ≤ e j)
    (hf : ∀ i m, N ≤ m → ((stripMatrix π β e *ᵥ g) i).coeff m = 0) : g = 0 := by
  funext j
  ext m
  rw [Pi.zero_apply, coeff_zero]
  exact coeff_eq_zero_of_strip π β hβ e he g N hf j m (by have := hN j; omega)

end RectangularH3.DuetU2
