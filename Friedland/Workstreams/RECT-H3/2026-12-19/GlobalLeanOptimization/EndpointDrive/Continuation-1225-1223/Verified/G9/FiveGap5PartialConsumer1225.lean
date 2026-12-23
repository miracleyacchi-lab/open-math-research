import FiveM10Valid1225
import FiveM12Valid1225

namespace RectangularH3.Backwards107
/-- Finite family of exactly the locally accepted witnesses, directly used by
the small-deficit field with the original Q. -/
theorem grid_five_gap5_partial_family1225 {m : ℕ}
    (hm : m=10 ∨ m=12) :
    GridSpan 5 (2*m) (2*m+5) (5*m+3) := by
  rcases hm with rfl | rfl
  · exact FiveM10Plan1225.grid_5_20_25_1225
  · exact FiveM12Plan1225.grid_5_24_29_1225

def fiveGap5PartialHit1225 : Scope := fun a b c =>
  fiveM10Hit1225 a b c ∨ fiveM12Hit1225 a b c
theorem valid_five_gap5_partial1225 : Valid fiveGap5PartialHit1225 := by
  intro a b c hs h
  rcases h with h | h
  · exact valid_fiveM10_1225 hs h
  · exact valid_fiveM12_1225 hs h

theorem small_deficit_leaf_without_five_partial_iff1225 (Q : Scope) :
    (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
      GridSpan a b c (expected a b c)) ↔
    (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
      ¬fiveGap5PartialHit1225 a b c → GridSpan a b c (expected a b c)) := by
  constructor
  · intro h a b c hs hq hd _
    exact h hs hq hd
  · intro h a b c hs hq hd
    by_cases hf : fiveGap5PartialHit1225 a b c
    · exact valid_five_gap5_partial1225 hs hf
    · exact h hs hq hd hf
#print axioms grid_five_gap5_partial_family1225
#print axioms valid_five_gap5_partial1225
#print axioms small_deficit_leaf_without_five_partial_iff1225
end RectangularH3.Backwards107
