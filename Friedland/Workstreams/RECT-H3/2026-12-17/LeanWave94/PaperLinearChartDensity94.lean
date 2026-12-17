import PaperChartVelocityMatrix94
import PaperSupportVelocityRank93

/-! Select exactly the rank of the actual allowed labelled quotient
velocities, even when the chosen chart has more entries than that rank. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Matrix Polynomial BigOperators
variable {K R P I J W : Type} [Field K] [Infinite K] [Fintype R] [Fintype P]
  [DecidableEq P] [Fintype J] [AddCommGroup W] [Module K W]

theorem linear_chart_density94
    (S : Set (Matrix R P K)) (G : Matrix R P K)
    (A₀ : Matrix P I K) (p : P ↪ I) (hp : (A₀.submatrix id p).det ≠ 0)
    (b : Basis J K W) (L : W →ₗ[K] Matrix R P K)
    (arcs : ∀ w : W, ∃ (A : Matrix P P K[X]) (C₁ : Matrix R P K[X]) (g : K[X]),
      A.det.eval 0 ≠ 0 ∧ g.eval 0 ≠ 0 ∧
      (A.det.eval 0)⁻¹ • jet0Mat83 (C₁*A.adjugate)=G ∧
      (A.det.eval 0)⁻¹ • (jet1Mat83 (C₁*A.adjugate) -
         A.det.derivative.eval 0 • G)=L w ∧
      (∀ t, A.det.eval t ≠ 0 → g.eval t ≠ 0 →
        C₁.map (evalRingHom t) * (A.map (evalRingHom t))⁻¹ ∈ S)) :
    ∃ r : Fin (finrank K (LinearMap.range ((support_expand93 (R:=R) A₀).comp L))) ↪ R × P,
      PolynomialDense88 ((fun B : Matrix R P K => fun l => B (r l).1 (r l).2) '' S) := by
  rw [support_velocity_rank93 A₀ p hp L, ← chart_velocity_rank94 b L]
  apply rank_selected_pivot_dense94 S G
  intro v
  obtain ⟨A,C₁,g,hA,hg,hG,hJ,hs⟩ := arcs (∑ j, v j • b j)
  refine ⟨A,C₁,g,hA,hg,hG,fun i j => ?_,hs⟩
  rw [chart_velocity_eval94 b L v]
  exact congrArg (fun X : Matrix R P K => X i j) hJ

#print axioms linear_chart_density94
end RectangularH3.Paper
