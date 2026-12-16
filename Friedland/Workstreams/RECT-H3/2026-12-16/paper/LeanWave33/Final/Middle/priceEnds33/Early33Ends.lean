import Early33Prices
import MiddleSurface29
import ShearSelector32
import OddTailGate21

/-! Reduce only the small-wing deficit obligations, with no import
of the large interior certificate archives. -/
namespace RectangularH3.Middle33
open Middle29 ShortPencil SplitBatch27.Upper35

def Rebate (a b c : ℕ) : Prop :=
  Bidirectional a b c ∨ Steiner.Directed.Certified32 a b c ∨ Wide.OddCertified a b c

instance (a b c : ℕ) : Decidable (Rebate a b c) := by
  unfold Rebate
  infer_instance

theorem rebate_grid {a b c : ℕ} (h : Rebate a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with p|q|r
  · exact bidirectional_grid p
  · exact Steiner.Directed.certified_grid32 q
  · exact Wide.odd_certified_grid r

def UnpaidEnds (a b : ℕ) : Prop :=
  ∀ d, L a b + 3 ≤ d → d ≤ 3*b →
    let t := endFor a b d
    Strict a b t → 2*L a b ≤ t+5 → expected a b t = a*b-d →
    simple a b t = false → ¬Wide.Certified a b t → ¬Rebate a b t →
    GridSpan a b t (expected a b t)

theorem unpaid_iff {a b : ℕ} : DeficitEnds a b ↔ UnpaidEnds a b := by
  constructor
  · exact fun h d lo hi hs hc he hsimp hwide _ => h d lo hi hs hc he hsimp hwide
  intro h d lo hi
  dsimp only
  intro hs hc he hsimp hwide
  by_cases hg : Rebate a b (endFor a b d)
  · exact rebate_grid hg
  exact h d lo hi hs hc he hsimp hwide hg

theorem upper_grid {a b c : ℕ} (ha : 13 ≤ a) (hs : Strict a b c)
    (hc : 2*L a b ≤ c+5) (hd : deficit a b c ≤ 3*b)
    (hg : UnpaidEnds a b) : GridSpan a b c (expected a b c) :=
  upper_of_endpoints ha hs hc hd (unpaid_iff.mpr hg)

theorem two_strips_unpaid {a b : ℕ} (ha : 13 ≤ a) (mid : Interior a b) :
    (∀ c, Strict a b c → GridSpan a b c (expected a b c)) ↔
      ShortEnds a b ∧ UnpaidEnds a b :=
  (two_strips ha mid).trans (and_congr Iff.rfl unpaid_iff)

/-- An actual projection from the last axis of the swapped example. -/
theorem swapped_interval {c : ℕ} (lo : 112 ≤ c) (hi : c ≤ 114) :
    GridSpan 14 15 c (expected 14 15 c) := by
  have he : expected 14 15 c = expected 14 15 114 := by
    have h : c=112 ∨ c=113 ∨ c=114 := by omega
    rcases h with rfl|rfl|rfl <;> decide +kernel
  exact grid_on_smaller_critical_plateau hi he (complex_of_grid swapped_example.2.2)

#print axioms rebate_grid
#print axioms unpaid_iff
#print axioms upper_grid
#print axioms two_strips_unpaid
#print axioms swapped_interval
end RectangularH3.Middle33
