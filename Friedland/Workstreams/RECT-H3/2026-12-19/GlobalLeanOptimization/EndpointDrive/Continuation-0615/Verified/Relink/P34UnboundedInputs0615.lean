import P34GapClosedBoxes0615
import P32SmallDeficitResidual0534
namespace RectangularH3.Backwards107

abbrev P34Guard0615 := orderedRankTopGuard0411 p34OrderedHits0615

/-- All surviving true rank tops are outside the wide exact G9 gaps
whenever they are at or above L, including the unbounded leaves. -/
def P34WideGapFree0615 (a b c : ℕ) : Prop :=
  L a b≤c → ∀ t : ℕ, 6≤t → 2*t+1≤a →
    deficit a b c≠t*(L a b-t+1)

def P34SmallDeficitInterior0615 (a b c : ℕ) : Prop :=
  b+1<smallRankLow0225 a b (expected a b c) ∧
    (∃ s : ℕ, 0<s ∧ s<L a b ∧
      (deficit a b c=L a b+s ∨ deficit a b c=2*L a b+s)) ∧
    c=expected a b c*L a b/deficit a b c ∧
    (expected a b c*L a b)%deficit a b c < (expected a b c%a)*L b c ∧
    (expected a b c*L a b)%deficit a b c < (expected a b c%b)*L a c ∧
    0<deficit a b c%a ∧ 0<deficit a b c%b

theorem p34_guard_wide_gap_free0615 {a b c : ℕ}
    (hs : Strict a b c) (hg : P34Guard0615 a b c) :
    P34WideGapFree0615 a b c := by
  obtain ⟨hp,htop⟩ := hg
  rw [p34_cut_list_readback0615] at hp
  intro hc t ht ha
  exact no_wide_exact_gap_p34_0615 hs htop hp hc ht ha

theorem p34_guard_small_deficit_interior0615 {a b c : ℕ}
    (hs : Strict a b c) (hg : P34Guard0615 a b c)
    (hd : deficit a b c≤3*b) : P34SmallDeficitInterior0615 a b c := by
  obtain ⟨hp,htop⟩ := hg
  rw [p34_cut_list_readback0615] at hp
  exact p32_small_deficit_exact_arithmetic0534 hs htop hp.1.1 hd

/-- Exact unbounded obligations, not an enumeration. Every extra
restriction is implied by the actual canonical residual guard. -/
def P34NormalizedUnboundedInputs0615 : Prop :=
  (∀ {a b c}, Strict a b c → P34Guard0615 a b c → P34WideGapFree0615 a b c →
    c≤L a b+4 → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → P34Guard0615 a b c → P34WideGapFree0615 a b c →
    deficit a b c≤3*b → P34SmallDeficitInterior0615 a b c → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → P34Guard0615 a b c → P34WideGapFree0615 a b c →
    L a b+5≤c → 3*b<deficit a b c → 7≤a → a≤12 → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → P34Guard0615 a b c → P34WideGapFree0615 a b c →
    L a b+5≤c → 3*b<deficit a b c → 48≤a → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → P34Guard0615 a b c → P34WideGapFree0615 a b c →
    L a b+5≤c → 3*b<deficit a b c → 13≤a → a≤24 → 65≤b → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → P34Guard0615 a b c → P34WideGapFree0615 a b c →
    L a b+5≤c → 3*b<deficit a b c → 25≤a → a≤47 → 400*a≤b → GridSpan a b c (expected a b c))

theorem p34_normalized_unbounded_iff0615 :
    RemainingUnboundedLeafInputs0450 P34Guard0615 ↔ P34NormalizedUnboundedInputs0615 := by
  constructor
  · rintro ⟨hE,hD,hF,hL,hW,hO⟩
    exact ⟨fun hs hg _ hc => hE hs hg hc,
      fun hs hg _ hd _ => hD hs hg hd,
      fun hs hg _ hc hd ha hb => hF hs hg hc hd ha hb,
      fun hs hg _ hc hd ha => hL hs hg hc hd ha,
      fun hs hg _ hc hd ha hb hw => hW hs hg hc hd ha hb hw,
      fun hs hg _ hc hd ha hb hw => hO hs hg hc hd ha hb hw⟩
  · rintro ⟨hE,hD,hF,hL,hW,hO⟩
    exact ⟨fun hs hg hc => hE hs hg (p34_guard_wide_gap_free0615 hs hg) hc,
      fun hs hg hd => hD hs hg (p34_guard_wide_gap_free0615 hs hg) hd
        (p34_guard_small_deficit_interior0615 hs hg hd),
      fun hs hg hc hd ha hb => hF hs hg (p34_guard_wide_gap_free0615 hs hg) hc hd ha hb,
      fun hs hg hc hd ha => hL hs hg (p34_guard_wide_gap_free0615 hs hg) hc hd ha,
      fun hs hg hc hd ha hb hw => hW hs hg (p34_guard_wide_gap_free0615 hs hg) hc hd ha hb hw,
      fun hs hg hc hd ha hb hw => hO hs hg (p34_guard_wide_gap_free0615 hs hg) hc hd ha hb hw⟩

theorem official_p34_iff_normalized_unbounded_and_gap_closed_boxes0615 :
    H3Exact ↔ P34NormalizedUnboundedInputs0615 ∧ P34GapClosedBoxInputs0615 :=
  official_p34_iff_gap_closed_rank_boxes0615.trans
    (and_congr p34_normalized_unbounded_iff0615 Iff.rfl)

#print axioms p34_guard_wide_gap_free0615
#print axioms p34_guard_small_deficit_interior0615
#print axioms p34_normalized_unbounded_iff0615
#print axioms official_p34_iff_normalized_unbounded_and_gap_closed_boxes0615
end RectangularH3.Backwards107
