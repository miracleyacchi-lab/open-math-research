import FiveGap5PartialConsumer1225
import FiveM15Valid1225
import FiveM13Valid1225
import FiveM11Valid1302

namespace RectangularH3.Backwards107
/-- Finite family of exactly the locally accepted witnesses, directly used by
the small-deficit field with the original Q. -/
theorem grid_five_gap5_five_family1302 {m : ℕ}
    (hm : (((m=10 ∨ m=12) ∨ m=15) ∨ m=13) ∨ m=11) :
    GridSpan 5 (2*m) (2*m+5) (5*m+3) := by
  rcases hm with ((h | rfl) | rfl) | rfl
  · exact grid_five_gap5_partial_family1225 h
  · exact FiveM15Plan1225.grid_5_30_35_1225
  · exact FiveM13Plan1225.grid_5_26_31_1225
  · exact FiveM11Plan1302.grid_5_22_27_1302

def fiveGap5FiveHit1302 : Scope := fun a b c =>
  ((fiveGap5PartialHit1225 a b c ∨ fiveM15Hit1225 a b c) ∨ fiveM13Hit1225 a b c) ∨ fiveM11Hit1302 a b c
theorem valid_five_gap5_five1302 : Valid fiveGap5FiveHit1302 := by
  intro a b c hs h
  rcases h with ((h | h) | h) | h
  · exact valid_five_gap5_partial1225 hs h
  · exact valid_fiveM15_1225 hs h
  · exact valid_fiveM13_1225 hs h
  · exact valid_fiveM11_1302 hs h

theorem small_deficit_leaf_without_five_five_iff1302 (Q : Scope) :
    (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
      GridSpan a b c (expected a b c)) ↔
    (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
      ¬fiveGap5FiveHit1302 a b c → GridSpan a b c (expected a b c)) := by
  constructor
  · intro h a b c hs hq hd _
    exact h hs hq hd
  · intro h a b c hs hq hd
    by_cases hf : fiveGap5FiveHit1302 a b c
    · exact valid_five_gap5_five1302 hs hf
    · exact h hs hq hd hf
#print axioms grid_five_gap5_five_family1302
#print axioms valid_five_gap5_five1302
#print axioms small_deficit_leaf_without_five_five_iff1302
end RectangularH3.Backwards107
