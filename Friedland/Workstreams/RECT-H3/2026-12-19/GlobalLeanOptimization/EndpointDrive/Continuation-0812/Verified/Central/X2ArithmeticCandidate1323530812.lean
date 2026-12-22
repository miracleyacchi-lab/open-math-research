import AllMarkedShortArithmeticGrid0812
namespace RectangularH3.Backwards107
open RectangularH3.EarlyTransport46
/-- Concrete nonuniform arithmetic ledger for the new general construction.
The finite check is only of the original ledger conditions; the geometric
rank follows from the all-marked-short actual theorem. -/
theorem all_marked_short_13_23_53_hit0812 : allMarkedShortHit0812 13 23 53 := by
  unfold allMarkedShortHit0812
  refine ⟨by decide,2,(finRotate 13).trans (finRotate 13),fun _=>1,
    ![117,119,140,140,140,140,140,140,140,140,140,140,107],
    ![22,20,0,0,0,0,0,0,0,0,0,0,32],?_⟩
  decide +kernel

theorem grid_13_23_53_all_marked_short0812 : GridSpan 13 23 53 183 := by
  have h := grid_of_all_marked_short_hit0812 all_marked_short_13_23_53_hit0812
  exact h

#print axioms all_marked_short_13_23_53_hit0812
#print axioms grid_13_23_53_all_marked_short0812
end RectangularH3.Backwards107
