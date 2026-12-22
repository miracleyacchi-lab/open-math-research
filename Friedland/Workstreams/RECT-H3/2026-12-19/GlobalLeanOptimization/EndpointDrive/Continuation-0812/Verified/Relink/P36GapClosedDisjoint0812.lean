import P36DirectConsumer0711
import P35GapFreeDirect0711
import ScopeDisjointUnbounded0711
namespace RectangularH3.Backwards107

theorem p36_direct_wide_gap_free0812 {a b c : ℕ} (hs : Strict a b c)
    (hg : P36DirectGuard0711 a b c) : DirectWideGapFree0711 a b c :=
  p35_direct_wide_gap_free0711 hs ((p36_direct_guard_increment0711 hs).mp hg).1

abbrev P36GapFreeGuard0812 (a b c : ℕ) : Prop :=
  P36DirectGuard0711 a b c ∧ DirectWideGapFree0711 a b c

def P36GapClosedDirectBoxes0812 : Prop :=
  ∀ a b r : ℕ, 4≤a → a≤b → 0<r → r<a*b →
    smallRankLow0225 a b r≤smallRankHigh0225 a b r →
    DirectFiniteRankBox0711 a b r →
    L a b+5≤smallRankHigh0225 a b r →
    3*b<a*b-r →
    scopeAfterSeven77170711 a b (smallRankHigh0225 a b r) →
    (∀ t : ℕ, 6≤t → 2*t+1≤a → a*b-r≠t*(L a b-t+1)) →
    GridSpan a b (smallRankHigh0225 a b r) r

theorem p36_gap_free_unbounded_iff0812 :
    DirectUnboundedInputs0711 P36DirectGuard0711 ↔
      DirectUnboundedInputs0711 P36GapFreeGuard0812 := by
  constructor
  · rintro ⟨hE,hD,hF,hL,hW,hO⟩
    exact ⟨fun hs ⟨hg,_⟩ hc=>hE hs hg hc,
      fun hs ⟨hg,_⟩ hd=>hD hs hg hd,
      fun hs ⟨hg,_⟩ hc hd ha hb=>hF hs hg hc hd ha hb,
      fun hs ⟨hg,_⟩ hc hd ha=>hL hs hg hc hd ha,
      fun hs ⟨hg,_⟩ hc hd ha hb hw=>hW hs hg hc hd ha hb hw,
      fun hs ⟨hg,_⟩ hc hd ha hb hw=>hO hs hg hc hd ha hb hw⟩
  · rintro ⟨hE,hD,hF,hL,hW,hO⟩
    exact ⟨fun hs hg hc=>hE hs ⟨hg,p36_direct_wide_gap_free0812 hs hg⟩ hc,
      fun hs hg hd=>hD hs ⟨hg,p36_direct_wide_gap_free0812 hs hg⟩ hd,
      fun hs hg hc hd ha hb=>hF hs ⟨hg,p36_direct_wide_gap_free0812 hs hg⟩ hc hd ha hb,
      fun hs hg hc hd ha=>hL hs ⟨hg,p36_direct_wide_gap_free0812 hs hg⟩ hc hd ha,
      fun hs hg hc hd ha hb hw=>hW hs ⟨hg,p36_direct_wide_gap_free0812 hs hg⟩ hc hd ha hb hw,
      fun hs hg hc hd ha hb hw=>hO hs ⟨hg,p36_direct_wide_gap_free0812 hs hg⟩ hc hd ha hb hw⟩

theorem p36_gap_closed_direct_boxes_iff0812 :
    DirectFiniteRankBoxInputs0711 scopeAfterSeven77170711 ↔
      P36GapClosedDirectBoxes0812 := by
  constructor
  · intro h a b r ha hb hr hR hw hbox hl hd hp _
    exact h a b r ha hb hr hR hw hbox hl hd hp
  · intro h a b r ha hb hr hR hw hbox hl hd hp
    obtain ⟨hs,he⟩ := direct_rank_top_window0711 ha hb hr hR hw
    have hg : P36DirectGuard0711 a b (smallRankHigh0225 a b r) :=
      ⟨hp,by rw [he]⟩
    apply h a b r ha hb hr hR hw hbox hl hd hp
    intro t ht hat heq
    have hGap := p36_direct_wide_gap_free0812 hs hg (by omega : L a b≤smallRankHigh0225 a b r) t ht hat
    apply hGap
    unfold deficit
    rwa [he]

theorem official_p36_iff_direct_gap_free_disjoint_boxes0812 :
    H3Exact ↔ DirectDisjointUnboundedInputs0711 P36GapFreeGuard0812 ∧ P36GapClosedDirectBoxes0812 :=
  official_p36_iff_direct_unbounded_and_boxes0711.trans
    (and_congr (p36_gap_free_unbounded_iff0812.trans (direct_disjoint_unbounded_iff0711 _)) p36_gap_closed_direct_boxes_iff0812)

#print axioms p36_gap_free_unbounded_iff0812
#print axioms p36_gap_closed_direct_boxes_iff0812
#print axioms official_p36_iff_direct_gap_free_disjoint_boxes0812
end RectangularH3.Backwards107
