import SmallLowerShape27
import MidLowerResult

namespace RectangularH3

/-- The checked lower band is removed from the proof obligations exactly.
This is a reduction, not a proof of the remaining twelve region fields. -/
theorem official_iff_paper_without_smallLower27 :
    H3Exact ↔ PaperWithoutSmallLower27 :=
  ⟨paper_without_smallLower_of_official27,
    fun rest => official_of_paper_inputs (rest.assemble Packet.Lower26.smallLower)⟩

#print axioms official_iff_paper_without_smallLower27
end RectangularH3
