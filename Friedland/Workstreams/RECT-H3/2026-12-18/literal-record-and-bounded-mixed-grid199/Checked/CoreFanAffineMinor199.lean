import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A selected-column determinant is a polynomial guard on the
affine normalized private columns. Its evaluation at the seed
certifies nonzeroness, with no additional genericity premise. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial

variable {K X Q C' : Type*} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype C'] [DecidableEq C']

noncomputable def coreAffineMinor199
    (b : Matrix Q C' K) (d : Q → C' → MvPolynomial X K) (select : Q ↪ C') :
    MvPolynomial X K :=
  (Matrix.of (fun i j => C (b i (select j)) + d i (select j)) : Matrix Q Q _).det

omit [Fintype C'] [DecidableEq C'] in
theorem core_affine_minor_eval199
    (b : Matrix Q C' K) (d : Q → C' → MvPolynomial X K) (select : Q ↪ C')
    (x : X → K) :
    eval x (coreAffineMinor199 b d select) =
      (Matrix.of (fun i j => b i (select j) + eval x (d i (select j))) : Matrix Q Q K).det := by
  unfold coreAffineMinor199
  rw [(eval x).map_det]
  congr 1
  ext i j
  simp

omit [Fintype C'] [DecidableEq C'] in
theorem core_affine_minor_nonzero199
    (b : Matrix Q C' K) (d : Q → C' → MvPolynomial X K) (select : Q ↪ C')
    (x : X → K) (hd : ∀ i j, eval x (d i (select j)) = 0)
    (hb : (b.submatrix id select).det ≠ 0) :
    coreAffineMinor199 b d select ≠ 0 := by
  intro h
  have hm := core_affine_minor_eval199 b d select x
  have h0 : (Matrix.of (fun i j => b i (select j) + eval x (d i (select j))) :
        Matrix Q Q K) = b.submatrix id select := by
    ext i j
    simp [hd]
  rw [h,map_zero,h0] at hm
  exact hb hm.symm

theorem core_minor_full_onto199 (B : Matrix Q C' K) (select : Q ↪ C')
    (h : (B.submatrix id select).det ≠ 0) :
    Function.Surjective B.mulVec := by
  classical
  have : Invertible (B.submatrix id select) :=
    Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr h)
  intro u
  let A := B.submatrix id select
  let w := (⅟ A).mulVec u
  let v : C' → K := fun j => if hj : ∃ i, select i = j then w (Classical.choose hj) else 0
  have hv (i : Q) : v (select i) = w i := by
    have hi : ∃ j, select j = select i := ⟨i,rfl⟩
    rw [show v (select i) = w (Classical.choose hi) by simp [v]]
    rw [select.injective (Classical.choose_spec hi)]
  have hM : B.mulVec v = A.mulVec w := by
    funext i
    change (∑ j, B i j * v j) = ∑ j : Q, B i (select j) * w j
    calc
      (∑ j, B i j * v j) =
          ∑ j ∈ Finset.univ.map select, B i j * v j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hn : ¬∃ q : Q, select q = j := by
          simpa using hj
        simp [v,hn]
      _ = ∑ j : Q, B i (select j) * w j := by simp [Finset.sum_map,hv]
  refine ⟨v,?_⟩
  rw [hM,show w = (⅟ A).mulVec u from rfl,Matrix.mulVec_mulVec,mul_invOf_self,Matrix.one_mulVec]

#print axioms core_affine_minor_nonzero199
#print axioms core_minor_full_onto199
end RectangularH3.FortyEight.SmallWide
