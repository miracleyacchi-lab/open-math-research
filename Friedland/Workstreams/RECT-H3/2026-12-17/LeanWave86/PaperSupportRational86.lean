import PaperPivotArc83

/-! Denominator-cleared chart for actual moving label columns.  The centered
form recovers the variation of every label from the graph's variation, provided
the common graph identity holds and the denominator is nonzero at the pivot. -/
namespace RectangularH3.Paper
open Matrix Polynomial
open scoped Polynomial
variable {K I J P : Type*} [Field K] [Fintype P]

theorem support_rational_jet86
    (d : K[X]) (N : Matrix I P K[X]) (A : Matrix P J K[X])
    (B : Matrix I J K[X])
    (hgraph : d • B = N * A)
    (hN : jet0Mat83 N = 0) (hB : jet0Mat83 B = 0)
    (hd : d.eval 0 ≠ 0) :
    jet1Mat83 B = ((d.eval 0)⁻¹ • jet1Mat83 N) * jet0Mat83 A := by
  have h := congrArg jet1Mat83 hgraph
  rw [jet1_smul83, jet1_mul83, hB, hN, smul_zero, zero_add,
    Matrix.zero_mul, add_zero] at h
  calc
    jet1Mat83 B = (d.eval 0)⁻¹ • (d.eval 0 • jet1Mat83 B) := by
      rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
    _ = _ := by rw [h, Matrix.smul_mul]

#print axioms support_rational_jet86
end RectangularH3.Paper
