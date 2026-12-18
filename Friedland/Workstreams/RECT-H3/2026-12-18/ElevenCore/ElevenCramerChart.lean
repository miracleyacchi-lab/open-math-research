import ElevenAdjugateCalculus

namespace RectangularH3.ElevenCore

theorem cramerInverse_eq_inv {J : Type*} [Fintype J] [DecidableEq J]
    (P : Matrix J J ℂ) (hd : P.det ≠ 0) :
    cramerInverse P = P⁻¹ := by
  classical
  letI : Invertible P.det := invertibleOfNonzero hd
  ext i j
  have h := Matrix.cramer_eq_adjugate_mulVec P (Pi.single j (1 : ℂ))
  have hi := congrFun h i
  have hn : cramerNumerator P i j = P.adjugate i j := by
    simpa [cramerNumerator, Matrix.cramer, Matrix.updateCol,
      Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq'] using hi
  rw [cramerInverse, hn, Matrix.inv_def]
  simp [div_eq_mul_inv, mul_comm]

theorem cramer_chart_strict
    {U J L : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [Fintype J] [DecidableEq J] [Fintype L]
    (P : U → Matrix J J ℂ) (N : L → J → U → ℂ)
    (DN : L → J → U →L[ℂ] ℂ) (x : U)
    (hp : P x = 1)
    (hP : ∀ i j, ∃ D : U →L[ℂ] ℂ,
      HasStrictFDerivAt (fun y => P y i j) D x)
    (hn : ∀ l j, N l j x = 0)
    (hdn : ∀ l j, HasStrictFDerivAt (N l j) (DN l j) x) :
    HasStrictFDerivAt
      (fun y (p : L × J) => ∑ j, N p.1 j y * cramerInverse (P y) j p.2)
      (ContinuousLinearMap.pi (fun p : L × J => DN p.1 p.2)) x := by
  classical
  have hd : (P x).det ≠ 0 := by simp [hp]
  choose DQ hDQ using fun i j => cramer_inverse_strict P x hP hd i j
  apply chart_matrix_strict N (fun i j y => cramerInverse (P y) i j)
    DN DQ x hn
  · intro i j
    rw [cramerInverse_eq_inv _ hd, hp]
    simp [Matrix.one_apply]
  · exact hdn
  · exact hDQ

#print axioms cramerInverse_eq_inv
#print axioms cramer_chart_strict

end RectangularH3.ElevenCore
