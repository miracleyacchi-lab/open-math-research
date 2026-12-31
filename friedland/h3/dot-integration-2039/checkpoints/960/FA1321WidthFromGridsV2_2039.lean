import FASelected1321AllBut192207RankBand2039
import FA1322FB124125FinalTrim2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem r192CoverFromGrid2039 (grid:GridSpan 13 21 75 192) :
    ExactGridRowCover2039 PostDPFA2039 ⟨13,21,192⟩ := by
  intro _
  change GridSpan 13 21 (smallRankHigh0225 13 21 192) 192
  rw [←rankHighNumeric_eq2039]
  have hh:rankHighNumeric2039 13 21 192=75 := by decide +kernel
  rw [hh]
  exact grid

theorem r207CoverFromGrid2039 (grid:GridSpan 13 21 100 207) :
    ExactGridRowCover2039 PostDPFA2039 ⟨13,21,207⟩ := by
  intro _
  change GridSpan 13 21 (smallRankHigh0225 13 21 207) 207
  rw [←rankHighNumeric_eq2039]
  have hh:rankHighNumeric2039 13 21 207=100 := by decide +kernel
  rw [hh]
  exact grid

theorem FA1321WidthFromGrids2039 (grid192:GridSpan 13 21 75 192)
    (grid207:GridSpan 13 21 100 207) : Box193 (AtWidth2039 PostDPFA2039 13 21) :=
  FA1321AllBut1922072039.widthIff1922072039.mpr ⟨r192CoverFromGrid2039 grid192,r207CoverFromGrid2039 grid207⟩

def PostDPFAMinus132113222039 : Scope :=
  fun a b r=>PostDPFAMinus13222039 a b r ∧ ¬(a=13∧b=21)

theorem FA_postDP_width13211322_trimFromGrids2039 (grid192:GridSpan 13 21 75 192)
    (grid207:GridSpan 13 21 100 207) :
    Box193 PostDPFAMinus13222039 ↔ Box193 PostDPFAMinus132113222039 := by
  constructor
  · intro h a b r p
    exact h a b r p.1
  · intro h a b r p w q mixed one either any
    by_cases e:a=13∧b=21
    · exact FA1321WidthFromGrids2039 grid192 grid207 a b r ⟨p.1,e.1,e.2⟩ w q mixed one either any
    · exact h a b r ⟨p,e⟩ w q mixed one either any

theorem finite1275_postDP_rows124125_width13211322_trimFromGrids2039 (grid192:GridSpan 13 21 75 192)
    (grid207:GridSpan 13 21 100 207) :
    finite1275 ↔ Box193 PostDPFAMinus132113222039 ∧ Box193 PostDPFBMinusRows1241252039 :=
  finite1275_postDP_width1322_rows124125_trim2039.trans
    (and_congr (FA_postDP_width13211322_trimFromGrids2039 grid192 grid207) Iff.rfl)

#print axioms r192CoverFromGrid2039
#print axioms r207CoverFromGrid2039
#print axioms FA1321WidthFromGrids2039
#print axioms PostDPFAMinus132113222039
#print axioms FA_postDP_width13211322_trimFromGrids2039
#print axioms finite1275_postDP_rows124125_width13211322_trimFromGrids2039
end RectangularH3.DotFiniteNarrow2039
