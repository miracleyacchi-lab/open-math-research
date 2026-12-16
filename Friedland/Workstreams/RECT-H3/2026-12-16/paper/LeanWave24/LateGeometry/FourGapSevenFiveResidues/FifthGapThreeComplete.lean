import FifthGapEarly
import FifthThreeChart

namespace RectangularH3.OneSided.Many.Fifth

/-- The whole third residue, starting at the first critical-rank width,
joins the prior residue-zero, one, two and six results. -/
theorem fifth_gap_except_four_five_twenty (b : ℕ) (hb : 19≤b)
    (h20 : b≠20) (h4 : b%7≠4) (h5 : b%7≠5) :
    GridSpan 4 b (b+7) (expected 4 b (b+7)) := by
  by_cases h3 : b%7=3
  · exact TailFlex.FifthThree.fifth_three_exact b hb h3
  · exact fifth_gap_early b hb (by omega)

def CoversFiveResidues (a b c : ℕ) : Prop :=
  a=4 ∧ c=b+7 ∧ 19≤b ∧ b≠20 ∧ b%7≠4 ∧ b%7≠5

theorem five_residue_grid {a b c : ℕ} (h : CoversFiveResidues a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with ⟨rfl,rfl,hb,h20,h4,h5⟩
  exact fifth_gap_except_four_five_twenty b hb h20 h4 h5

#print axioms fifth_gap_except_four_five_twenty
#print axioms five_residue_grid
end RectangularH3.OneSided.Many.Fifth
