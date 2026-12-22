import P36GapClosedDisjoint0812
import P36SmallDeficitInterior0812
namespace RectangularH3.Backwards107

def P36NormalizedUnbounded0812 : Prop :=
  (∀ {a b c}, Strict a b c → P36GapFreeGuard0812 a b c → c≤L a b+4 →
    3*b<deficit a b c → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → P36GapFreeGuard0812 a b c →
    deficit a b c≤3*b → DirectSmallDeficitInterior0812 a b c →
    GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → P36GapFreeGuard0812 a b c → L a b+5≤c →
    3*b<deficit a b c → 7≤a → a≤12 → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → P36GapFreeGuard0812 a b c → L a b+5≤c →
    3*b<deficit a b c → 48≤a → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → P36GapFreeGuard0812 a b c → L a b+5≤c →
    3*b<deficit a b c → 13≤a → a≤24 → 65≤b → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → P36GapFreeGuard0812 a b c → L a b+5≤c →
    3*b<deficit a b c → 25≤a → a≤47 → 400*a≤b → GridSpan a b c (expected a b c))

theorem p36_normalized_unbounded_iff0812 :
    DirectDisjointUnboundedInputs0711 P36GapFreeGuard0812 ↔ P36NormalizedUnbounded0812 := by
  constructor
  · rintro ⟨hE,hD,hF,hL,hW,hO⟩
    exact ⟨hE,fun hs hg hd _=>hD hs hg hd,hF,hL,hW,hO⟩
  · rintro ⟨hE,hD,hF,hL,hW,hO⟩
    refine ⟨hE,?_,hF,hL,hW,hO⟩
    intro a b c hs hg hd
    exact hD hs hg hd (p36_small_deficit_interior0812 hs hg.1.1 hg.1.2 hd)

theorem official_p36_iff_normalized_direct_boxes0812 :
    H3Exact ↔ P36NormalizedUnbounded0812 ∧ P36GapClosedDirectBoxes0812 :=
  official_p36_iff_direct_gap_free_disjoint_boxes0812.trans
    (and_congr p36_normalized_unbounded_iff0812 Iff.rfl)

#print axioms p36_normalized_unbounded_iff0812
#print axioms official_p36_iff_normalized_direct_boxes0812
end RectangularH3.Backwards107
