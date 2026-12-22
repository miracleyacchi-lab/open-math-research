import LowerOddBoundaryCutP250225
import FirstAxis7914XorValid0258
namespace RectangularH3.Backwards107
def scopeAfterNoncyclic79140258 : Scope :=
  afterHit scopeAfterLowerOddBoundary0225 noncyclic7914Hit0258

theorem official_after_noncyclic7914_0258 :
    H3Exact ↔ Ends scopeAfterNoncyclic79140258 :=
  official_after_lower_odd_boundary0225.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_noncyclic7914_0258)).trans all_iff_ends)
#print axioms official_after_noncyclic7914_0258
end RectangularH3.Backwards107
