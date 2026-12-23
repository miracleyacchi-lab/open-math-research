import FiveGap5FiveConsumer1302
import FiveM16Valid1302
import FiveM21Valid1302

namespace RectangularH3.Backwards107
/-- Finite family of exactly the locally accepted witnesses, directly used by
the small-deficit field with the original Q. -/
theorem grid_five_gap5_seven_family1338 {m : ℕ}
    (hm : (((((m=10 ∨ m=12) ∨ m=15) ∨ m=13) ∨ m=11) ∨ m=16) ∨ m=21) :
    GridSpan 5 (2*m) (2*m+5) (5*m+3) := by
  rcases hm with ((h | rfl) | rfl)
  · exact grid_five_gap5_five_family1302 h
  · exact FiveM16Plan1302.grid_5_32_37_1302
  · exact FiveM21Plan1302.grid_5_42_47_1302

def fiveGap5SevenHit1338 : Scope := fun a b c =>
  ((fiveGap5FiveHit1302 a b c) ∨ fiveM16Hit1302 a b c) ∨ fiveM21Hit1302 a b c
theorem valid_five_gap5_seven1338 : Valid fiveGap5SevenHit1338 := by
  intro a b c hs h
  rcases h with ((h | h) | h)
  · exact valid_five_gap5_five1302 hs h
  · exact valid_fiveM16_1302 hs h
  · exact valid_fiveM21_1302 hs h

theorem small_deficit_leaf_without_five_seven_iff1338 (Q : Scope) :
    (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
      GridSpan a b c (expected a b c)) ↔
    (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
      ¬fiveGap5SevenHit1338 a b c → GridSpan a b c (expected a b c)) := by
  constructor
  · intro h a b c hs hq hd _
    exact h hs hq hd
  · intro h a b c hs hq hd
    by_cases hf : fiveGap5SevenHit1338 a b c
    · exact valid_five_gap5_seven1338 hs hf
    · exact h hs hq hd hf
#print axioms grid_five_gap5_seven_family1338
#print axioms valid_five_gap5_seven1338
#print axioms small_deficit_leaf_without_five_seven_iff1338
end RectangularH3.Backwards107
