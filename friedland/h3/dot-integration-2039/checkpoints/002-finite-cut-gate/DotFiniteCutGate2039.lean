import RangesAA1292
import RangesAA1314
namespace RectangularH3.Reduction980
set_option Elab.async false
/-- The accepted mid1293 condition cannot remove any point with minimum dimension at least 13. -/
theorem dot_no_covers1292_of_ge13 {a b d : Nat} (ha : 13 ≤ a) :
    ¬ covers1292 a b d := by
  unfold covers1292
  omega
/-- The later candidate ready1315 cut likewise cannot reduce either finite box. -/
theorem dot_no_new1314_of_ge13 {a b E d : Nat} (ha : 13 ≤ a) :
    ¬ new1314 a b E d := by
  unfold new1314
  omega
#print axioms dot_no_covers1292_of_ge13
#print axioms dot_no_new1314_of_ge13
end RectangularH3.Reduction980
