import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace RectangularH3.X2
open Polynomial Matrix
open scoped BigOperators

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

/-- The literal (I+S,mathrm{diag}(T^{d_j})) used in §8.26. -/
noncomputable def longIdealMatrix1237 (S : Matrix I I k) (d : I → ℕ) :
    Matrix I I k[X] :=
  1 + Matrix.of (fun i j => C (S i j) * X ^ d j)

theorem long_ideal_coeff1237 (S : Matrix I I k) (d : I → ℕ)
    (G : I → k[X]) (r : ℕ) (i : I) :
    ((longIdealMatrix1237 S d).mulVec G i).coeff r =
      (G i).coeff r + S.mulVec (fun j => if d j ≤ r then (G j).coeff (r-d j) else 0) i := by
  classical
  unfold longIdealMatrix1237
  rw [Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply,coeff_add]
  congr 1
  simp only [Matrix.mulVec,dotProduct, finsetSum_coeff, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']

/-- The complete width-at-most-q case in §8.27: the leading nonzero
coefficient cannot disappear under the actual cyclic shift matrix.
This works on the same polynomial image, with no bound on G assumed. -/
theorem long_width_le_q_zero1237 (S : Matrix I I k) (d : I → ℕ)
    (hS : Function.Injective S.mulVec) (q : ℕ) (hq : 0 < q)
    (hd : ∀ j, q ≤ d j) (F G : I → k[X])
    (he : (longIdealMatrix1237 S d).mulVec G = F)
    (hF : ∀ i r, q ≤ r → (F i).coeff r = 0) : F = 0 := by
  classical
  suffices hG : G = 0 by simpa [hG,Matrix.mulVec_zero] using he.symm
  by_contra hn
  let U := Finset.univ.biUnion (fun i : I => (G i).support)
  have hne : U.Nonempty := by
    obtain ⟨i,hi⟩ : ∃ i, G i ≠ 0 := by
      by_contra hn'; push Not at hn'
      exact hn (funext hn')
    obtain ⟨n, hni⟩ := support_nonempty.mpr hi
    exact ⟨n, Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,hni⟩⟩
  let m := U.max' hne
  have hm : m ∈ U := Finset.max'_mem U hne
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hm
  let r := m+d j
  have hr : m<r := by have := hd j; omega
  have hqr : q≤r := (hd j).trans (Nat.le_add_left _ _)
  have hrG (i : I) : (G i).coeff r = 0 := by
    by_contra hh
    have hm' : r ∈ U := Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,mem_support_iff.mpr hh⟩
    exact (not_le_of_gt hr) (Finset.le_max' U r hm')
  let w : I → k := fun j => if d j ≤ r then (G j).coeff (r-d j) else 0
  have hw : S.mulVec w = 0 := by
    funext i
    have h := long_ideal_coeff1237 S d G r i
    have hf := congrArg (fun f : I → k[X] => (f i).coeff r) he
    rw [hf,hF i r hqr,hrG i,zero_add] at h
    exact h.symm
  have hw0 : w = 0 := hS (by rw [hw,Matrix.mulVec_zero])
  have hj0 := congrFun hw0 j
  have hjle : d j ≤ r := Nat.le_add_left _ _
  apply (mem_support_iff.mp hj)
  change (if d j ≤ r then (G j).coeff (r-d j) else 0) = 0 at hj0
  rw [if_pos hjle] at hj0
  have hsub : r-d j=m := by dsimp [r]; omega
  rwa [hsub] at hj0

#print axioms long_ideal_coeff1237
#print axioms long_width_le_q_zero1237
end RectangularH3.X2
