import DirectUnboundedRankJumpOdd1550
import WidthSixAllThree1550
namespace RectangularH3.Backwards107

/-- Same six genuine rank-top leaves. Only the unconditional new d=3 ray
is added to the exclusions of the early leaf. The overlapping early
points of the second leaf are supplied by that same complete early leaf
using the already accepted rank-jump recovery consumer. -/
def DirectUnboundedRankJumpSixThree1550 (P : Scope) : Prop :=
  (∀ {a b c}, Strict a b c → ScopeRankTopGuard0711 P a b c → c≤L a b+4 →
    ¬shortEarlyClosedHit1442 a b c → earlyRankJump1520 a b c →
    ¬sixShortTwoHit1520 a b c → ¬sixShortThreeHit1550 a b c → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → ScopeRankTopGuard0711 P a b c → deficit a b c≤3*b → L a b+5≤c →
    ¬band91Hit0013 a b c → ¬fiveGap5SevenHit1338 a b c → ¬halfRemainderHit1520 a b c → ¬evenTwoRowSlackHit1520 a b c → ¬oddTwoRowSlackHit1550 a b c →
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

theorem direct_unbounded_rank_jump_six_three_iff1550 (P : Scope) (hrec : RankStepRecovery0225 P) :
    DirectUnboundedRankJumpOdd1550 P ↔ DirectUnboundedRankJumpSixThree1550 P := by
  let Q := ScopeRankTopGuard0711 P
  have hE := early_rank_jump_six_three_consume1550 Q
  constructor
  · intro ⟨he,hd,hf,hl,hw,ho⟩
    exact ⟨hE.mp @he,fun hs hq hdef _ hb hseven hh hslack hodd=>hd hs hq hdef hb hseven hh hslack hodd,hf,hl,hw,ho⟩
  · intro ⟨he,hd,hf,hl,hw,ho⟩
    have hOld : ∀ {a b c}, Strict a b c → Q a b c → c≤L a b+4 →
        ¬shortEarlyClosedHit1442 a b c → earlyRankJump1520 a b c →
        ¬sixShortTwoHit1520 a b c → GridSpan a b c (expected a b c) := hE.mpr @he
    have hEarly : ∀ {a b c}, Strict a b c → Q a b c → c≤L a b+4 → GridSpan a b c (expected a b c) :=
      ((early_rank_jump_consume1520 P hrec).trans (early_rank_jump_six_consume1520 Q)).mpr @hOld
    refine ⟨@hOld,?_,hf,hl,hw,ho⟩
    intro a b c hs hq hdef hb hseven hh hslack hodd
    by_cases hlate : L a b+5≤c
    · exact hd hs hq hdef hlate hb hseven hh hslack hodd
    · exact hEarly hs hq (by omega)

theorem direct_unbounded_rank_jump_six_three_consume1550 (P : Scope) (hrec : RankStepRecovery0225 P) :
    DirectUnboundedInputs0711 (ScopeRankTopGuard0711 P) ↔ DirectUnboundedRankJumpSixThree1550 P :=
  (direct_unbounded_rank_jump_odd_consume1550 P hrec).trans (direct_unbounded_rank_jump_six_three_iff1550 P hrec)

#print axioms direct_unbounded_rank_jump_six_three_iff1550
#print axioms direct_unbounded_rank_jump_six_three_consume1550
end RectangularH3.Backwards107
