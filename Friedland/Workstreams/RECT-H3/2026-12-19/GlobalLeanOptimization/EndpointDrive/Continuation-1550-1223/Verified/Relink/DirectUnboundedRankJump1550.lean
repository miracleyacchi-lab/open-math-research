import DirectUnboundedRefined1550
import WidthSixAllTwo1520
import FirstAxesUpperTrim1520
namespace RectangularH3.Backwards107

/-- Actual six-leaf consumer, retaining all previous C reductions; no
additional Cap condition. Uses the original RankStepRecovery input. -/
def DirectUnboundedRankJump1550 (P : Scope) : Prop :=
  (∀ {a b c}, Strict a b c → ScopeRankTopGuard0711 P a b c → c≤L a b+4 →
    ¬shortEarlyClosedHit1442 a b c → earlyRankJump1520 a b c →
    ¬sixShortTwoHit1520 a b c → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → ScopeRankTopGuard0711 P a b c → deficit a b c≤3*b →
    ¬band91Hit0013 a b c → ¬fiveGap5SevenHit1338 a b c → ¬halfRemainderHit1520 a b c → ¬evenTwoRowSlackHit1520 a b c →
    GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → ScopeRankTopGuard0711 P a b c → L a b+5≤c →
    3*b<deficit a b c → 7≤a → a≤12 →
    3*c<(a-3)*L a b → (a≤8→c+6≤2*L a b) → (a=9→c<2*L a b) → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → ScopeRankTopGuard0711 P a b c → L a b+5≤c →
    3*b<deficit a b c → 48≤a → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → ScopeRankTopGuard0711 P a b c → L a b+5≤c →
    3*b<deficit a b c → 13≤a → a≤24 → 65≤b →
    GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → ScopeRankTopGuard0711 P a b c → L a b+5≤c →
    3*b<deficit a b c → 25≤a → a≤47 → 400*a≤b →
    GridSpan a b c (expected a b c))



theorem direct_unbounded_rank_jump_iff1550 (P : Scope) (hrec : RankStepRecovery0225 P) :
    DirectUnboundedRefined1550 (ScopeRankTopGuard0711 P) ↔ DirectUnboundedRankJump1550 P := by
  let Q := ScopeRankTopGuard0711 P
  have hEarly := (early_short_consume1442 Q).symm.trans
    ((early_rank_jump_consume1520 P hrec).trans (early_rank_jump_six_consume1520 Q))
  constructor
  · intro ⟨he,hd,hf,hl,hw,ho⟩
    exact ⟨hEarly.mp @he,hd,fun hs hq hc hh ha hb _ _ _=>hf hs hq hc hh ha hb,hl,hw,ho⟩
  · intro ⟨he,hd,hf,hl,hw,ho⟩
    refine ⟨hEarly.mpr @he,hd,?_,hl,hw,ho⟩
    intro a b c hs hQ hc hh ha hb
    obtain ⟨h1,h2,h3⟩ := first_axes_upper_trim1520 hs hh ha
    exact hf hs hQ hc hh ha hb h1 h2 h3

#print axioms direct_unbounded_rank_jump_iff1550
end RectangularH3.Backwards107
