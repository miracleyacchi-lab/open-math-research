import X2PhysicalSegmentMoment0245
import Mathlib.Tactic.Ring
import X2PhysicalShortMomentKernel0245

/-! Prescribed lower moments and prescribed output in the same short
segment, V24 §8.42. The chosen color may vary from coordinate to
coordinate because the one kernel vector is nonzero on every node. -/
namespace RectangularH3.X2
open scoped BigOperators
open Matrix

theorem short_moment_and_output_0245
    {K J : Type*} [Field K] {n : ℕ}
    (α : Fin (n+1) → K) (hi : Function.Injective α)
    (hn : ∀ i, α i ≠ 0) (r : ℕ) (selected : J → Fin (n+1))
    (h : Fin n → J → K) (y : J → K) :
    ∃ X : Fin (n+1) → J → K,
      (∀ (l : Fin n) (j : J), (∑ i, α i ^ (l:ℕ) * X i j) = h l j) ∧
      (∀ j, α (selected j) ^ r * X (selected j) j = y j) := by
  classical
  let M := (Matrix.vandermonde α).transpose
  have hd : M.det ≠ 0 := by
    change (Matrix.vandermonde α).transpose.det ≠ 0
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hi
  have hM : Function.Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  let request (j : J) : Fin (n+1) → K := Fin.lastCases 0 (fun l : Fin n => h l j)
  choose x hx using fun j : J => hM (request j)
  let w := shortMomentKernel0245 α
  let d (j : J) := α (selected j) ^ r * w (selected j)
  let q (j : J) := (y j - α (selected j) ^ r * x j (selected j)) / d j
  let X (i : Fin (n+1)) (j : J) := x j i + w i * q j
  refine ⟨X,?_,?_⟩
  · intro l j
    have hbase : (∑ i, α i ^ (l:ℕ) * x j i) = h l j := by
      have t := congrFun (hx j) l.castSucc
      change _ = request j l.castSucc at t
      simpa [M,Matrix.mulVec,dotProduct,Matrix.vandermonde,request] using t
    have hker : (∑ i, α i ^ (l:ℕ) * w i) = 0 := by
      have hh := short_moment_kernel_exact_0245 α hi l.castSucc
      have ne : n ≠ (l:ℕ) := (Nat.ne_of_lt l.isLt).symm
      simpa [w, ne] using hh
    simp only [X,mul_add,Finset.sum_add_distrib,hbase]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul,hker,zero_mul,add_zero]
  · intro j
    have hdenom : d j ≠ 0 :=
      mul_ne_zero (pow_ne_zero r (hn _)) (short_moment_kernel_ne_zero_0245 α hi _)
    change α (selected j) ^ r * (x j (selected j) + w (selected j) * q j) = y j
    rw [mul_add,← mul_assoc,show α (selected j) ^ r * w (selected j) = d j from rfl]
    rw [mul_comm (d j),show q j = (y j - α (selected j) ^ r * x j (selected j)) / d j from rfl,
      div_mul_cancel₀ _ hdenom]
    ring
 
#print axioms short_moment_and_output_0245
end RectangularH3.X2
