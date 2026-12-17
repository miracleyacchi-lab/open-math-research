import PaperSupportRationalArc93
import PaperFibreSpecialize88

/-! ArcDirections for normalized coordinates taken from specific physical
support chart entries, allowing further geometric nonvanishing guards. -/
namespace RectangularH3.Paper
open Matrix Polynomial
open scoped Polynomial Matrix
variable {K P R L : Type} [Field K] [Infinite K] [Fintype P] [DecidableEq P]

theorem actual_pivot_dominance93
    (S : Set (L → K)) (i : L → R) (j : L → P) (G : Matrix R P K)
    (arcs : ∀ v : L → K, ∃ (A : Matrix P P K[X]) (C₁ : Matrix R P K[X]) (g : K[X]),
      A.det.eval 0 ≠ 0 ∧ g.eval 0 ≠ 0 ∧
      (A.det.eval 0)⁻¹ • jet0Mat83 (C₁*A.adjugate) = G ∧
      (∀ l, ((A.det.eval 0)⁻¹ • (jet1Mat83 (C₁*A.adjugate) -
        A.det.derivative.eval 0 • G)) (i l) (j l) = v l) ∧
      (∀ t, A.det.eval t ≠ 0 → g.eval t ≠ 0 →
        (fun l => (C₁.map (evalRingHom t) * (A.map (evalRingHom t))⁻¹) (i l) (j l)) ∈ S)) :
    PolynomialDense88 S := by
  have hS : PaperDominance57.ArcDirections S (fun l => G (i l) (j l)) := by
    apply regular_arcs_guarded87
    intro v
    obtain ⟨A,C₁,g,hA,hg,hG,hJ,hs⟩ := arcs v
    refine ⟨fun l => pivotNumerator93 A C₁ G (i l) (j l), A.det,g,hA,hg,?_,?_,?_⟩
    · intro l
      have h := (pivot_numerator_at_zero93 A C₁ hA (i l) (j l)).1
      rwa [hG] at h
    · intro l
      have h := (pivot_numerator_at_zero93 A C₁ hA (i l) (j l)).2
      rw [hG] at h
      exact h.trans (hJ l)
    · intro t ht ht'
      have h := funext (fun l => pivot_rational_trajectory93 A C₁ G t ht (i l) (j l))
      rw [h]
      exact hs t ht ht'
  exact fun p hp => PaperDominance57.separates hS p hp

#print axioms actual_pivot_dominance93
end RectangularH3.Paper
