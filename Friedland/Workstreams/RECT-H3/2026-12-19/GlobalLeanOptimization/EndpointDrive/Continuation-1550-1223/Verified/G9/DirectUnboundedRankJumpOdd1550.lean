import DirectUnboundedRankJump1550
import OddTwoRowSlackLeaf1550
namespace RectangularH3.Backwards107

/-- Actual six-leaf consumer, retaining all previous C reductions; no
additional Cap condition. Uses the original RankStepRecovery input. -/
def DirectUnboundedRankJumpOdd1550 (P : Scope) : Prop :=
  (∀ {a b c}, Strict a b c → ScopeRankTopGuard0711 P a b c → c≤L a b+4 →
    ¬shortEarlyClosedHit1442 a b c → earlyRankJump1520 a b c →
    ¬sixShortTwoHit1520 a b c → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → ScopeRankTopGuard0711 P a b c → deficit a b c≤3*b →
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




/-- Retain D's latest early and first-axis rank-top reductions. Only the
smallDeficit leaf is restricted by the new actual odd-d geometry. -/
theorem direct_unbounded_rank_jump_odd_iff1550 (P : Scope) :
    DirectUnboundedRankJump1550 P ↔ DirectUnboundedRankJumpOdd1550 P := by
  constructor
  · intro ⟨he,hd,hf,hl,hw,ho⟩
    exact ⟨he,fun hs hq hdef hb hseven hh hslack _=>hd hs hq hdef hb hseven hh hslack,hf,hl,hw,ho⟩
  · intro ⟨he,hd,hf,hl,hw,ho⟩
    let Q' : Scope := fun a b c => ScopeRankTopGuard0711 P a b c ∧ ¬band91Hit0013 a b c ∧
      ¬fiveGap5SevenHit1338 a b c ∧ ¬halfRemainderHit1520 a b c ∧ ¬evenTwoRowSlackHit1520 a b c
    have hnew : ∀ {a b c}, Strict a b c → Q' a b c → deficit a b c≤3*b →
        ¬oddTwoRowSlackHit1550 a b c → GridSpan a b c (expected a b c) := by
      intro a b c hs hq hdef hn
      exact hd hs hq.1 hdef hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2 hn
    have hfull : ∀ {a b c}, Strict a b c → Q' a b c → deficit a b c≤3*b → GridSpan a b c (expected a b c) :=
      (small_deficit_leaf_without_odd_two_row_slack_iff1550 Q').mpr @hnew
    exact ⟨he,fun hs hq hdef hb hseven hh hslack=>hfull hs ⟨hq,hb,hseven,hh,hslack⟩ hdef,hf,hl,hw,ho⟩

theorem direct_unbounded_rank_jump_odd_consume1550 (P : Scope) (hrec : RankStepRecovery0225 P) :
    DirectUnboundedInputs0711 (ScopeRankTopGuard0711 P) ↔ DirectUnboundedRankJumpOdd1550 P :=
  (direct_unbounded_refined_slack_consume1550 (ScopeRankTopGuard0711 P)).trans
    ((direct_unbounded_rank_jump_iff1550 P hrec).trans (direct_unbounded_rank_jump_odd_iff1550 P))

#print axioms direct_unbounded_rank_jump_odd_iff1550
#print axioms direct_unbounded_rank_jump_odd_consume1550
end RectangularH3.Backwards107
