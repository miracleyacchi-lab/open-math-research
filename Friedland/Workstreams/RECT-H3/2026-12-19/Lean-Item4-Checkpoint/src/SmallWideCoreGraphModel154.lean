import SmallWideCoreGraphChart154

namespace RectangularH3.FortyEight.SmallWide
open Matrix
noncomputable section
variable {s w : ℕ}

/-- Cramer coordinates describe the very same marked plane, written as
a graph over the seed row with all values in the fixed complement. -/
theorem core_graph_model154 (F B : Matrix (Fin w) (Fin s) ℂ)
    (L : Matrix (Fin s) (Fin w) ℂ) (hL : L * F = 1)
    (hdet : (L*B).det ≠ 0) :
    ∃ U : Matrix (Fin w) (Fin s) ℂ,
      L*U = 1 ∧ U*(L*B) = B ∧ L*((1-F*L)*U) = 0 ∧
      U = F + (L*B).det⁻¹ • ((1-F*L)*B*(L*B).adjugate) := by
  let A := L*B
  let U := A.det⁻¹ • (B*A.adjugate)
  have h1 : L * U = 1 := by
    change L * (A.det⁻¹ • (B*A.adjugate)) = 1
    rw [Matrix.mul_smul,← Matrix.mul_assoc,show L*B = A from rfl,
      Matrix.mul_adjugate,smul_smul,inv_mul_cancel₀ hdet,one_smul]
  have h2 : U * A = B := by
    change (A.det⁻¹ • (B*A.adjugate)) * A = B
    rw [Matrix.smul_mul,Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,
      Matrix.mul_one,smul_smul,inv_mul_cancel₀ hdet,one_smul]
  have hG : U = F + (1-F*L)*U := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h1,Matrix.mul_one]
    abel
  refine ⟨U,h1,h2,?_,?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hL, Matrix.one_mul, sub_self, Matrix.zero_mul]
  ·
    calc
      U = F + (1-F*L)*U := hG
      _ = _ := by
        change F + (1-F*L) * (A.det⁻¹ • (B*A.adjugate)) = _
        rw [Matrix.mul_smul,← Matrix.mul_assoc]

#print axioms core_graph_model154
end
end RectangularH3.FortyEight.SmallWide
