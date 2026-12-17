import PaperSupportPivotJet93
import PaperBlockRank85
import PaperRankOpenClosure92

/-! Transfer the actual polynomial-word rank bound (known on the regular
Gale open) to the physical pivot blocks used by the support chart. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Matrix Polynomial
variable {K P R F E I : Type} [Field K] [Infinite K]
    [Fintype P] [DecidableEq P] [Fintype R] [Fintype F] [Fintype E] [Fintype I]

omit [DecidableEq P] [Fintype R] in
theorem physical_support_blocks93
    (W : Matrix E I K[X]) (e : P ⊕ R ≃ E) (q : P ⊕ F ≃ I)
    (g : K[X]) (hg : g.eval 0 ≠ 0)
    (h : ∀ t, g.eval t ≠ 0 → (W.map (evalRingHom t)).rank ≤ Fintype.card P) :
    let M := W.submatrix e q
    ∀ t, finrank K (LinearMap.range (blockMap83 (M.toBlocks₁₁.map (evalRingHom t))
        (M.toBlocks₁₂.map (evalRingHom t)) (M.toBlocks₂₁.map (evalRingHom t))
        (M.toBlocks₂₂.map (evalRingHom t)))) ≤ Fintype.card P := by
  have hW : ∀ t, (W.map (evalRingHom t)).rank ≤ Fintype.card P :=
    polynomial_rank_bound_closed92 W g (fun hn => hg (by simp [hn])) _ h
  intro M t
  rw [←blockMap_rank85]
  have hm : fromBlocks (M.toBlocks₁₁.map (evalRingHom t)) (M.toBlocks₁₂.map (evalRingHom t))
      (M.toBlocks₂₁.map (evalRingHom t)) (M.toBlocks₂₂.map (evalRingHom t)) =
        (W.map (evalRingHom t)).submatrix e q := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [hm, Matrix.rank_submatrix]
  exact hW t

#print axioms physical_support_blocks93
end RectangularH3.Paper
