import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic

/-! The finitely many scalar prescriptions use one common λ. A right
inverse of the leading matrix identifies a monic characteristic
polynomial obstruction for each prescription. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix Polynomial
open scoped BigOperators
noncomputable section

theorem common_lambda_surjective195 {K I U Q : Type*} [Field K] [Infinite K]
    [Fintype I] [Fintype U] [Fintype Q] [DecidableEq Q]
    (A : I → Matrix Q U K) (B : Matrix Q U K)
    (hB : Function.Surjective B.mulVec) :
    ∃ l : K, l ≠ 0 ∧ ∀ i, Function.Surjective (A i+l • B).mulVec := by
  classical
  let col (j : Q) := Classical.choose (hB (Pi.single j 1))
  have hcol (j : Q) : B.mulVec (col j)=Pi.single j 1 := Classical.choose_spec (hB (Pi.single j 1))
  let S : Matrix U Q K := fun u j => col j u
  have hS : B*S=1 := by
    ext i j
    change (B.mulVec (col j)) i = (1 : Matrix Q Q K) i j
    rw [hcol,Matrix.one_apply]
    by_cases he : i=j
    · subst j
      simp
    · have hn : j≠i := Ne.symm he
      simp_all
  let poly (i : I) := (-(A i*S)).charpoly
  have hpoly : ∀ i, poly i ≠ 0 := fun i => (Matrix.charpoly_monic _).ne_zero
  let P : K[X] := Polynomial.X * ∏ i, poly i
  have hP : P ≠ 0 := mul_ne_zero Polynomial.X_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ => hpoly i)
  obtain ⟨l,hl⟩ : ∃ l, P.eval l ≠ 0 := by
    by_contra! h
    exact hP (Polynomial.zero_of_eval_zero P h)
  dsimp only [P] at hl
  rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_prod] at hl
  refine ⟨l,left_ne_zero_of_mul hl,fun i => ?_⟩
  have hi : (poly i).eval l ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hl)) i (Finset.mem_univ i)
  have he : ((A i+l • B)*S).det=(poly i).eval l := by
    rw [Matrix.add_mul,Matrix.smul_mul,hS]
    dsimp only [poly]
    rw [Matrix.eval_charpoly,sub_neg_eq_add,add_comm]
    congr 1
    ext i j
    by_cases hh : i=j <;> simp [Matrix.scalar,hh]
  have hOnto : Function.Surjective (((A i+l • B)*S).mulVec) :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (he ▸ hi)))
  intro y
  obtain ⟨v,hv⟩ := hOnto y
  exact ⟨S.mulVec v,by rwa [Matrix.mulVec_mulVec]⟩

#print axioms common_lambda_surjective195
end
end RectangularH3.FortyEight.SmallWide
