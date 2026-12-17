import PaperSchurOnArc83
import PaperSupportNormalizedJet92

/-! The numerator of the actual normalized physical support graph, not
an auxiliary chart variable, computes the quotient derivative on every
pivot and nonpivot word. -/

namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Polynomial Matrix
variable {K P F R : Type} [Field K] [Infinite K] [Fintype P] [DecidableEq P]
    [Fintype F] [Fintype R]

omit [Infinite K] [Fintype R] [DecidableEq P] in
theorem graph_at_zero93 {T : Type} (d : K[X]) (N : Matrix R P K[X])
    (U : Matrix P T K[X]) (V : Matrix R T K[X])
    (hd : d.eval 0 ≠ 0) (h : d • V = N * U) :
    jet0Mat83 V = ((d.eval 0)⁻¹ • jet0Mat83 N) * jet0Mat83 U := by
  have hh := congrArg jet0Mat83 h
  rw [jet0_smul83, jet0_mul83] at hh
  calc
    _ = (d.eval 0)⁻¹ • (d.eval 0 • jet0Mat83 V) := by
      rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
    _ = _ := by rw [hh, Matrix.smul_mul]

theorem physical_support_pivot_jet93 (A : Matrix P P K[X]) (B : Matrix P F K[X])
    (C₁ : Matrix R P K[X]) (D : Matrix R F K[X])
    (hA : A.det.eval 0 ≠ 0)
    (hr : ∀ t : K, A.det.eval t ≠ 0 →
      finrank K (LinearMap.range (blockMap83 (A.map (evalRingHom t))
        (B.map (evalRingHom t)) (C₁.map (evalRingHom t)) (D.map (evalRingHom t)))) ≤
        Fintype.card P) :
    let d := A.det
    let N := C₁*A.adjugate
    let G := (d.eval 0)⁻¹ • jet0Mat83 N
    let J := (d.eval 0)⁻¹ • (jet1Mat83 N-d.derivative.eval 0 • G)
    jet0Mat83 C₁ = G * jet0Mat83 A ∧ jet0Mat83 D = G * jet0Mat83 B ∧
      jet1Mat83 C₁-G*jet1Mat83 A = J * jet0Mat83 A ∧
      jet1Mat83 D-G*jet1Mat83 B = J * jet0Mat83 B := by
  have hn : A.det ≠ 0 := fun h => hA (by simp [h])
  let N := C₁*A.adjugate
  have hp : A.det • C₁ = N*A := by
    change A.det • C₁ = (C₁*A.adjugate)*A
    rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  have hf : A.det • D = N*B := schur_for_rank_arc83 A B C₁ D hn hr
  have hC := graph_at_zero93 A.det N A C₁ hA hp
  have hD := graph_at_zero93 A.det N B D hA hf
  have hN : jet0Mat83 N = A.det.eval 0 • ((A.det.eval 0)⁻¹ • jet0Mat83 N) := by
    rw [smul_smul, mul_inv_cancel₀ hA, one_smul]
  exact ⟨hC,hD,support_normalized_jet92 _ _ _ _ _ hp hN hC hA,
    support_normalized_jet92 _ _ _ _ _ hf hN hD hA⟩

#print axioms physical_support_pivot_jet93
end RectangularH3.Paper
