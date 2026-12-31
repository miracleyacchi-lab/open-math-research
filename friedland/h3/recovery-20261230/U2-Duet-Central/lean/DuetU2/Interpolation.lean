import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# 第8.42節の補間に関する事実

第24版第8.42節（補題8.5 の証明の一部）で使う三つの事実を Lean で示す。

1. 相異なる節点 `β` と、節点と異なる `z` について、Lagrange 補間の係数
   `∏_{j≠i} (z-β_j)/(β_i-β_j)` は全て非零（`lagrange_coeff_ne_zero`）。
2. 非零で相異なる `m` 個の節点では、一次から `m` 次までの行列 `(β_i^(j+1))` は可逆
   （「定数から k 次までの可逆行列に各列の節点を掛けたもの」, `det_shifted_vandermonde_ne_zero`）。
3. 相異なる `m+1` 個の節点で次数 `0..m-1` の条件 `Σ_i w_i β_i^e = 0` の解は、
   どの座標も零でない（零でなければ）。さらに解空間は一次元
   （「一成分でも零なら残りの正方行列により全て零になる」,
   `vandermonde_kernel_coord_ne_zero`, `vandermonde_kernel_exists`,
   `vandermonde_kernel_unique`）。
-/

namespace RectangularH3.DuetU2

open Matrix Finset

variable {K : Type*} [Field K]

/-- 1. Lagrange 係数の非零性。 -/
theorem lagrange_coeff_ne_zero {m : ℕ} (β : Fin m → K) (hβ : Function.Injective β)
    (z : K) (hz : ∀ j, z ≠ β j) (i : Fin m) :
    (∏ j ∈ univ.erase i, (z - β j) / (β i - β j)) ≠ 0 := by
  refine prod_ne_zero_iff.mpr (fun j hj => div_ne_zero (sub_ne_zero.mpr (hz j)) ?_)
  refine sub_ne_zero.mpr (fun h => ?_)
  exact (mem_erase.mp hj).1 (hβ h).symm

/-- 一次から `m` 次までの行列は、Vandermonde 行列の各行に節点を掛けたもの。 -/
theorem shifted_vandermonde_eq {m : ℕ} (β : Fin m → K) :
    (Matrix.of fun i (j : Fin m) => β i ^ ((j : ℕ) + 1)) = diagonal β * vandermonde β := by
  ext i j
  rw [diagonal_mul, vandermonde_apply, of_apply, pow_succ]
  ring

/-- 2. 非零で相異なる節点では一次から `m` 次までの行列は可逆。 -/
theorem det_shifted_vandermonde_ne_zero {m : ℕ} (β : Fin m → K)
    (hβ : Function.Injective β) (h0 : ∀ i, β i ≠ 0) :
    (Matrix.of fun i (j : Fin m) => β i ^ ((j : ℕ) + 1)).det ≠ 0 := by
  rw [shifted_vandermonde_eq, det_mul, det_diagonal]
  exact mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => h0 i))
    (det_vandermonde_ne_zero_iff.mpr hβ)

/-- 次数 `0..m-1` の条件を行列で書いたもの：`(cond β) e i = β i ^ e`。 -/
def cond {m : ℕ} (β : Fin (m + 1) → K) : Matrix (Fin m) (Fin (m + 1)) K :=
  Matrix.of fun e i => β i ^ (e : ℕ)

theorem cond_mulVec_apply {m : ℕ} (β : Fin (m + 1) → K) (w : Fin (m + 1) → K) (e : Fin m) :
    (cond β *ᵥ w) e = ∑ i, w i * β i ^ (e : ℕ) := by
  simp [cond, mulVec, dotProduct, mul_comm]

/-- `i` 番目の節点を除いた正方 Vandermonde 系。 -/
theorem cond_mulVec_eq_of_zero {m : ℕ} (β : Fin (m + 1) → K) (w : Fin (m + 1) → K)
    (i : Fin (m + 1)) (hi : w i = 0) :
    cond β *ᵥ w = (vandermonde (β ∘ i.succAbove))ᵀ *ᵥ (w ∘ i.succAbove) := by
  ext e
  rw [cond_mulVec_apply, Fin.sum_univ_succAbove _ i, hi, zero_mul, zero_add]
  simp [mulVec, dotProduct, vandermonde_apply, transpose_apply, mul_comm]

/-- 3a. 解の各座標は非零（解が零でない限り）。 -/
theorem vandermonde_kernel_coord_ne_zero {m : ℕ} (β : Fin (m + 1) → K)
    (hβ : Function.Injective β) (w : Fin (m + 1) → K) (hw : cond β *ᵥ w = 0)
    (hne : w ≠ 0) (i : Fin (m + 1)) : w i ≠ 0 := by
  intro hi
  apply hne
  have hdet : (vandermonde (β ∘ i.succAbove))ᵀ.det ≠ 0 := by
    rw [det_transpose]
    exact det_vandermonde_ne_zero_iff.mpr (hβ.comp Fin.succAbove_right_injective)
  have h0 : w ∘ i.succAbove = 0 :=
    eq_zero_of_mulVec_eq_zero hdet (by rw [← cond_mulVec_eq_of_zero β w i hi, hw])
  ext j
  rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨k, rfl⟩
  · rw [h, hi]; rfl
  · exact congrFun h0 k

/-- 3b. 零でない解が存在する（正方行列に零行を足して行列式が零になることから）。 -/
theorem vandermonde_kernel_exists {m : ℕ} (β : Fin (m + 1) → K) :
    ∃ w : Fin (m + 1) → K, w ≠ 0 ∧ cond β *ᵥ w = 0 := by
  classical
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of fun e i => if h : (e : ℕ) < m then cond β ⟨e, h⟩ i else 0
  have hA : A.det = 0 := by
    apply det_eq_zero_of_row_eq_zero (Fin.last m)
    intro i
    simp [A]
  obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_iff.mpr hA
  refine ⟨w, hw0, ?_⟩
  ext e
  have := congrFun hw (Fin.castSucc e)
  simpa [A, mulVec, dotProduct, cond] using this

/-- 3c. 解空間は一次元：二つの解の一方は他方の定数倍。 -/
theorem vandermonde_kernel_unique {m : ℕ} (β : Fin (m + 1) → K)
    (hβ : Function.Injective β) (w w' : Fin (m + 1) → K) (hw : cond β *ᵥ w = 0)
    (hne : w ≠ 0) (hw' : cond β *ᵥ w' = 0) : ∃ t : K, w' = t • w := by
  refine ⟨w' 0 / w 0, ?_⟩
  have h0 : w 0 ≠ 0 := vandermonde_kernel_coord_ne_zero β hβ w hw hne 0
  by_contra hne'
  have hv : cond β *ᵥ (w' - (w' 0 / w 0) • w) = 0 := by
    rw [mulVec_sub, mulVec_smul, hw, hw', smul_zero, sub_zero]
  have hv0 : w' - (w' 0 / w 0) • w ≠ 0 := fun h => hne' (sub_eq_zero.mp h)
  apply vandermonde_kernel_coord_ne_zero β hβ _ hv hv0 0
  simp [div_mul_cancel₀ _ h0]

end RectangularH3.DuetU2
