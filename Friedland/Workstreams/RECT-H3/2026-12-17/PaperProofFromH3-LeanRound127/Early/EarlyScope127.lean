import EarlyDiagonal127
import PaperOrder126

namespace RectangularH3.Backwards107

/-- Precisely the residual callback for row 1 after the actual even
diagonal and its same-rank projections are supplied. -/
theorem early_callback_after_even127 {P : Scope} :
    (∀ {a b c}, Need P a b c → c ≤ L a b+4 → Goal a b c) ↔
    (∀ {a b c}, Need P a b c → c ≤ L a b+4 →
      ¬ EarlyEvenDiagonalHit127 a b c → Goal a b c) := by
  constructor
  · intro h a b c hs he _
    exact h hs he
  · intro h a b c hs he
    by_cases hit : EarlyEvenDiagonalHit127 a b c
    · exact early_even_diagonal_grid127 hs.strict hit
    · exact h hs he hit

/-- Same removal in the full early-first scope. In the backward direction
only the unhandled scope remains a callback; Middle is not constructed
here. -/
theorem paper_rows_iff_after_even127 {P : Scope} (m : Middle) :
    PaperRows P ↔ PaperRows (afterEvenDiagonal127 P) := by
  calc
    PaperRows P ↔ OpenCells P := paperRows_iff_openCells
    _ ↔ All P := ⟨all_of_cells m, cells_of_all⟩
    _ ↔ All (afterEvenDiagonal127 P) := all_after_even_diagonal127
    _ ↔ OpenCells (afterEvenDiagonal127 P) := ⟨cells_of_all, all_of_cells m⟩
    _ ↔ PaperRows (afterEvenDiagonal127 P) := paperRows_iff_openCells.symm

theorem literal_iff_after_even127 (m : Middle) :
    Reference.H3 ↔ PaperRows (afterEvenDiagonal127 full) :=
  (literal_h3_iff_paperRows m).trans (paper_rows_iff_after_even127 m)

#print axioms early_callback_after_even127
#print axioms paper_rows_iff_after_even127
#print axioms literal_iff_after_even127
end RectangularH3.Backwards107
