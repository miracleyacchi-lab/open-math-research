import Band91SingletonSupply0013
import ScopeDirectRankBoxes0711
namespace RectangularH3.Backwards107

/-- The BAND singleton is actually discharged from the small-deficit
field, without importing or re-proving the cumulative official chain. -/
theorem small_deficit_leaf_without_band_iff1225 (Q : Scope) :
    (∀ {a b c}, Strict a b c → Q a b c →
      deficit a b c≤3*b → GridSpan a b c (expected a b c)) ↔
    (∀ {a b c}, Strict a b c → Q a b c →
      deficit a b c≤3*b → ¬band91Hit0013 a b c →
      GridSpan a b c (expected a b c)) := by
  constructor
  · intro h a b c hs hq hd _
    exact h hs hq hd
  · intro h a b c hs hq hd
    by_cases hB : band91Hit0013 a b c
    · exact band91_singleton_grid_supply0013 hs hB
    · exact h hs hq hd hB

/-- Consume the strict BAND supply in precisely the uniform
small-deficit field of the existing final six-input consumer. -/
theorem direct_unbounded_small_deficit_band_discharge1225 (Q : Scope)
    (he : ∀ {a b c}, Strict a b c → Q a b c → c≤L a b+4 →
      GridSpan a b c (expected a b c))
    (hd : ∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
      ¬band91Hit0013 a b c → GridSpan a b c (expected a b c))
    (hf : ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c →
      3*b<deficit a b c → 7≤a → a≤12 → GridSpan a b c (expected a b c))
    (hl : ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c →
      3*b<deficit a b c → 48≤a → GridSpan a b c (expected a b c))
    (hw : ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c →
      3*b<deficit a b c → 13≤a → a≤24 → 65≤b →
      GridSpan a b c (expected a b c))
    (ho : ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c →
      3*b<deficit a b c → 25≤a → a≤47 → 400*a≤b →
      GridSpan a b c (expected a b c)) :
    DirectUnboundedInputs0711 Q :=
  ⟨he, (small_deficit_leaf_without_band_iff1225 Q).mpr @hd, hf, hl, hw, ho⟩
#print axioms small_deficit_leaf_without_band_iff1225
#print axioms direct_unbounded_small_deficit_band_discharge1225
end RectangularH3.Backwards107
