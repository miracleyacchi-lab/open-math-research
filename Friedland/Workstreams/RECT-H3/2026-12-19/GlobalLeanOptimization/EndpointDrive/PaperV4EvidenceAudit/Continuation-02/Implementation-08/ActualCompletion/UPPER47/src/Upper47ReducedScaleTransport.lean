import Upper47RawReducedEquations

open MvPolynomial
open scoped BigOperators
namespace RectangularH3.External.Upper47

noncomputable section
variable {G : Type*} (L : MarkedLayout G) (g h : G)
variable {I H : Type*}

abbrev PairPoly := MvPolynomial (PairVar L g h) ℤ

/-- Clearing the P and D pivot denominators rescales each original reduced
entry by their product, uniformly over all four row types. -/
theorem raw_reduced_scale
    (J : Matrix (SourceLabels L g) I (PairPoly L g h))
    (F : Matrix (Cell L h) H (PairPoly L g h))
    (a b : PairPoly L g h) (r : ReducedRow L g h) (c : I × H) :
    rawReducedEntry L g h (a • J) (b • F) r c =
      (a * b) * rawReducedEntry L g h J F r c := by
  have hJ (u : Cell L g) :
      (∑ l, (a • J) l c.1 * rawProduct L g h (srcVar L g h) l u) =
        a * ∑ l, J l c.1 * rawProduct L g h (srcVar L g h) l u := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  cases r
  · simp only [rawReducedEntry, Matrix.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ b, ← Finset.mul_sum]
    ring
  · simp only [rawReducedEntry, Matrix.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ b, ← Finset.mul_sum]
    ring
  · simp only [rawReducedEntry]
    rw [hJ]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [rawReducedEntry]
    rw [hJ]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring

end
end RectangularH3.External.Upper47

#print axioms RectangularH3.External.Upper47.raw_reduced_scale
