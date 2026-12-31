import FASelected1322WidthFromGrid2039
import FBV4Row125PaidTrim2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

def PostDPFAMinus13222039 : Scope :=
  fun a b r=>PostDPFA2039 a b r ∧ ¬(a=13∧b=22)

theorem FA_postDP_width1322_trimFromGrid2039 (grid:GridSpan 13 22 107 219) :
    Box193 PostDPFA2039 ↔ Box193 PostDPFAMinus13222039 := by
  constructor
  · intro h a b r p
    exact h a b r p.1
  · intro h a b r p w q mixed one either any
    by_cases e:a=13∧b=22
    · exact FA1322WidthFromGrid2039 grid a b r ⟨p,e.1,e.2⟩ w q mixed one either any
    · exact h a b r ⟨p,e⟩ w q mixed one either any

theorem finite1275_postDP_row125_width1322_trimFromGrid2039 (grid:GridSpan 13 22 107 219) :
    finite1275 ↔ Box193 PostDPFAMinus13222039 ∧ Box193 PostDPFBMinusRow1252039 :=
  finite1275_postDP_row125_trim2039.trans (and_congr (FA_postDP_width1322_trimFromGrid2039 grid) Iff.rfl)

#print axioms PostDPFAMinus13222039
#print axioms FA_postDP_width1322_trimFromGrid2039
#print axioms finite1275_postDP_row125_width1322_trimFromGrid2039
end RectangularH3.DotFiniteNarrow2039
