import SmallDeficitBandConsumer1225
import WidthEarlyFirstAxesConsumer1442
import FiveGap5SevenConsumer1338
import HalfRemainderLeaf1520
namespace RectangularH3.Backwards107

/-- The precise six unbounded leaves, with all prior exclusions retained.
The true-top predicate Q remains unchanged and there is no extra Cap Q. -/
def DirectUnboundedRefined1520 (Q : Scope) : Prop :=
  (∀ {a b c}, Strict a b c → Q a b c → c≤L a b+4 →
    ¬shortEarlyClosedHit1442 a b c → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
    ¬band91Hit0013 a b c → ¬fiveGap5SevenHit1338 a b c → ¬halfRemainderHit1520 a b c →
    GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c →
    3*b<deficit a b c → 7≤a → a≤12 → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c →
    3*b<deficit a b c → 48≤a → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c →
    3*b<deficit a b c → 13≤a → a≤24 → 65≤b →
    GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c →
    3*b<deficit a b c → 25≤a → a≤47 → 400*a≤b →
    GridSpan a b c (expected a b c))

theorem direct_unbounded_refined_iff1520 (Q : Scope) :
    DirectUnboundedInputs0711 Q ↔ DirectUnboundedRefined1520 Q := by
  constructor
  · intro ⟨he,hd,hf,hl,hw,ho⟩
    exact ⟨fun hs hq hc _=>he hs hq hc,
      fun hs hq hd' _ _ _=>hd hs hq hd',hf,hl,hw,ho⟩
  · intro ⟨he,hd,hf,hl,hw,ho⟩
    have hEarly : ∀ {a b c},Strict a b c→Q a b c→c≤L a b+4→GridSpan a b c (expected a b c) := (early_short_consume1442 Q).mpr @he
    have hSmall : ∀ {a b c},Strict a b c→Q a b c→deficit a b c≤3*b→
      ¬band91Hit0013 a b c→GridSpan a b c (expected a b c) := by
      intro a b c hs hq hdef hband
      by_cases hSeven : fiveGap5SevenHit1338 a b c
      · exact valid_five_gap5_seven1338 hs hSeven
      · by_cases hHalf:halfRemainderHit1520 a b c
        · exact valid_half_remainder1520 hs hHalf
        · exact hd hs hq hdef hband hSeven hHalf
    exact direct_unbounded_small_deficit_band_discharge1225 Q @hEarly @hSmall @hf @hl @hw @ho

#print axioms direct_unbounded_refined_iff1520
end RectangularH3.Backwards107
