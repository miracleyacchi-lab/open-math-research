import LowerOddBoundaryCutP250225
import MatchingAnyMultiple0258
namespace RectangularH3.Backwards107

/-- All multiples, not just the small-deficit chamber: actual ancestor Matching
    rules out divisible deficit on the exact P26 scope. -/
theorem p26_no_matching_hit0258 {a b c : ℕ}
    (hp : scopeAfterLowerOddBoundary0225 a b c) :
    ¬allBoundaryMatchingHit0702 a b c := by
  have h : afterHit scopeAfterAllPencilSpare0702 allBoundaryMatchingHit0702 a b c := hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact h.2.2

theorem p26_deficit_not_multiple0258 {a b c t : ℕ}
    (hs : Strict a b c) (hp : scopeAfterLowerOddBoundary0225 a b c) :
    deficit a b c ≠ t*L a b := by
  intro h
  exact p26_no_matching_hit0258 hp (matching_hit_any_deficit_multiple0258 hs h)

theorem p26_deficit_remainder_pos0258 {a b c : ℕ}
    (hs : Strict a b c) (hp : scopeAfterLowerOddBoundary0225 a b c) :
    0 < deficit a b c % L a b := by
  by_contra! h
  have hzero : deficit a b c % L a b = 0 := by omega
  have he := Nat.mod_add_div (deficit a b c) (L a b)
  rw [hzero, zero_add, Nat.mul_comm] at he
  exact p26_deficit_not_multiple0258 (t:=deficit a b c / L a b) hs hp he.symm

#print axioms p26_no_matching_hit0258
#print axioms p26_deficit_not_multiple0258
#print axioms p26_deficit_remainder_pos0258
end RectangularH3.Backwards107
