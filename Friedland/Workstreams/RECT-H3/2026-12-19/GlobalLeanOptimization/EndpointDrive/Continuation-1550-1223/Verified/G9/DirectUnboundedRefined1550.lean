import DirectUnboundedRefined1520
import EvenTwoRowSlackLeaf1520
namespace RectangularH3.Backwards107

/-- The precise six unbounded leaves, with all prior exclusions retained.
The true-top predicate Q remains unchanged and there is no extra Cap Q. -/
def DirectUnboundedRefined1550 (Q : Scope) : Prop :=
  (∀ {a b c}, Strict a b c → Q a b c → c≤L a b+4 →
    ¬shortEarlyClosedHit1442 a b c → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
    ¬band91Hit0013 a b c → ¬fiveGap5SevenHit1338 a b c → ¬halfRemainderHit1520 a b c → ¬evenTwoRowSlackHit1520 a b c →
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


/-- Only the second of the six unbounded obligations changes. The original
Q and every existing exclusion are retained. The finite leaves are unchanged. -/
theorem direct_unbounded_refined_slack_iff1550 (Q : Scope) :
    DirectUnboundedRefined1520 Q ↔ DirectUnboundedRefined1550 Q := by
  constructor
  · intro ⟨he,hd,hf,hl,hw,ho⟩
    exact ⟨he,fun hs hq hdef hb hseven hh _=>hd hs hq hdef hb hseven hh,hf,hl,hw,ho⟩
  · intro ⟨he,hd,hf,hl,hw,ho⟩
    let Q' : Scope := fun a b c => Q a b c ∧ ¬band91Hit0013 a b c ∧
      ¬fiveGap5SevenHit1338 a b c ∧ ¬halfRemainderHit1520 a b c
    have hnew : ∀ {a b c}, Strict a b c → Q' a b c → deficit a b c≤3*b →
        ¬evenTwoRowSlackHit1520 a b c → GridSpan a b c (expected a b c) := by
      intro a b c hs hq hdef hn
      exact hd hs hq.1 hdef hq.2.1 hq.2.2.1 hq.2.2.2 hn
    have hfull : ∀ {a b c}, Strict a b c → Q' a b c → deficit a b c≤3*b → GridSpan a b c (expected a b c) := (small_deficit_leaf_without_even_two_row_slack_iff1520 Q').mpr @hnew
    exact ⟨he,fun hs hq hdef hb hseven hh=>hfull hs ⟨hq,hb,hseven,hh⟩ hdef,hf,hl,hw,ho⟩

theorem direct_unbounded_refined_slack_consume1550 (Q : Scope) :
    DirectUnboundedInputs0711 Q ↔ DirectUnboundedRefined1550 Q :=
  (direct_unbounded_refined_iff1520 Q).trans (direct_unbounded_refined_slack_iff1550 Q)

#print axioms direct_unbounded_refined_slack_iff1550
#print axioms direct_unbounded_refined_slack_consume1550
end RectangularH3.Backwards107
