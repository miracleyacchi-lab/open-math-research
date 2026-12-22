import P26NoDivisibleDeficit0258
import MatchingMinimalOwner0258
namespace RectangularH3.Backwards107
open scoped Nat
theorem p26_matching_owner_budget_excluded0258 {a b c : ℕ}
    (hs : Strict a b c) (hp : scopeAfterLowerOddBoundary0225 a b c) :
    expected a b c < c*(deficit a b c ⌈/⌉ L a b) := by
  by_contra! h
  exact p26_no_matching_hit0258 hp (matching_hit_minimal_owners0258 hs h)
#print axioms p26_matching_owner_budget_excluded0258
end RectangularH3.Backwards107
