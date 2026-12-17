import PaperSchurOnArc83
import PaperSupportRational86

/-! Take the actual graph numerator from a physical pivot block. The
Schur identity supplies the same numerator on all nonpivot labels. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Polynomial
variable {K P F R : Type*} [Field K] [Infinite K] [Fintype P] [DecidableEq P]
    [Fintype F] [Fintype R]

theorem physical_support_jet86 (A : Matrix P P K[X]) (B : Matrix P F K[X])
    (C₁ : Matrix R P K[X]) (D : Matrix R F K[X])
    (hA : (A.det).eval 0 ≠ 0)
    (hr : ∀ t : K, (A.det).eval t ≠ 0 →
      finrank K (LinearMap.range (blockMap83 (A.map (evalRingHom t))
        (B.map (evalRingHom t)) (C₁.map (evalRingHom t)) (D.map (evalRingHom t)))) ≤
          Fintype.card P)
    (hC : jet0Mat83 C₁ = 0) (hD : jet0Mat83 D = 0) :
    let G := (A.det.eval 0)⁻¹ • jet1Mat83 (C₁*A.adjugate)
    jet1Mat83 C₁ = G*jet0Mat83 A ∧ jet1Mat83 D = G*jet0Mat83 B := by
  have hd : A.det ≠ 0 := by
    intro he
    exact hA (by simp [he])
  have hN : jet0Mat83 (C₁*A.adjugate) = 0 := by
    rw [jet0_mul83,hC,Matrix.zero_mul]
  constructor
  · have hh : A.det • C₁ = (C₁*A.adjugate)*A := by
      rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
    exact support_rational_jet86 _ _ _ _ hh hN hC hA
  · exact support_rational_jet86 _ _ _ _ (schur_for_rank_arc83 A B C₁ D hd hr) hN hD hA

#print axioms physical_support_jet86
end RectangularH3.Paper
