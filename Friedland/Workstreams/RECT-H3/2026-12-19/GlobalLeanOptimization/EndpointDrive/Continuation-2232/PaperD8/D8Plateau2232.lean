import D8Blocks2232
import BandD8CriticalPlateau1139
import Case3aLowRoute

namespace RectangularH3.Backwards107
open scoped Nat

def d8PaperHit2232 (a b c : ℕ) : Prop :=
  a = 13 ∧ b = 38 ∧ 369 ≤ c ∧ c ≤ 375

theorem valid_d8_paper2232 :
    ∀ {a b c : ℕ}, Strict a b c → d8PaperHit2232 a b c →
      GridSpan a b c (expected a b c) := by
  intro a b c _ h
  rcases h with ⟨rfl,rfl,hl,hu⟩
  exact case3a_from_fixed_rank_endpoint hu ((case3a_d8_rank_iff_1139 c).mpr ⟨hl,hu⟩)
    D8Representative.grid_13_38_375_paper2232

#print axioms valid_d8_paper2232
end RectangularH3.Backwards107
