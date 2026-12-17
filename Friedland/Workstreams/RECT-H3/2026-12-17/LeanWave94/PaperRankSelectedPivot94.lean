import PaperSupportPivotDominance93
import PaperProjectedDerivative87

/-! Pick independent coordinates of the genuine pivot velocity matrix.
The support chart is dense on these selected entries, not necessarily
on all entries. The other regularity guards are kept on the same arc. -/
namespace RectangularH3.Paper
open Matrix Polynomial
open scoped Polynomial Matrix
variable {K P R J : Type} [Field K] [Infinite K] [Fintype P] [DecidableEq P]
  [Fintype R] [Fintype J]

theorem rank_selected_pivot_dense94
    (S : Set (Matrix R P K)) (G : Matrix R P K) (M : Matrix (R × P) J K)
    (arcs : ∀ v : J → K, ∃ (A : Matrix P P K[X]) (C₁ : Matrix R P K[X]) (g : K[X]),
      A.det.eval 0 ≠ 0 ∧ g.eval 0 ≠ 0 ∧
      (A.det.eval 0)⁻¹ • jet0Mat83 (C₁*A.adjugate)=G ∧
      (∀ i j, ((A.det.eval 0)⁻¹ • (jet1Mat83 (C₁*A.adjugate) -
        A.det.derivative.eval 0 • G)) i j = (M *ᵥ v) (i,j)) ∧
      (∀ t, A.det.eval t ≠ 0 → g.eval t ≠ 0 →
        C₁.map (evalRingHom t) * (A.map (evalRingHom t))⁻¹ ∈ S)) :
    ∃ r : Fin M.rank ↪ R × P,
      PolynomialDense88 ((fun B : Matrix R P K => fun l => B (r l).1 (r l).2) '' S) := by
  obtain ⟨r,hr⟩ := projected_derivative_surj87 M
  refine ⟨r,?_⟩
  apply actual_pivot_dominance93 _ (fun l => (r l).1) (fun l => (r l).2) G
  intro v
  obtain ⟨w,hw⟩ := hr v
  obtain ⟨A,C₁,g,hA,hg,hG,hJ,hs⟩ := arcs w
  refine ⟨A,C₁,g,hA,hg,hG,?_,?_⟩
  · intro l
    exact (hJ (r l).1 (r l).2).trans (congrFun hw l)
  · intro t ht ht'
    exact ⟨_,hs t ht ht',rfl⟩

#print axioms rank_selected_pivot_dense94
end RectangularH3.Paper
