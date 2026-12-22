import SevenFiniteLeafBoxes0450

namespace RectangularH3.Backwards107

/-- Three bounded boxes, indexed by the true rank. They are not asserted
    to be fully live: all actual ancestors and the nonempty window appear
    explicitly as premises, and high deficit is retained. -/
def FiniteRankBox0450 (a b r : ℕ) : Prop :=
  (13≤a ∧ a≤24 ∧ b≤64 ∧ r≤1343) ∨
  (25≤a ∧ a≤47 ∧ b<4*a ∧ b≤187 ∧ r≤8227) ∨
  (25≤a ∧ a≤47 ∧ 4*a≤b ∧ b<400*a ∧ b≤18799 ∧ r≤827155)

def FiniteRankBoxInputs0450 (hits : List Scope) : Prop :=
  ∀ a b r : ℕ, 4≤a → a≤b → 0<r → r<a*b →
    smallRankLow0225 a b r≤smallRankHigh0225 a b r →
    FiniteRankBox0450 a b r →
    L a b+5≤smallRankHigh0225 a b r →
    3*b<a*b-r →
    (∀ hit ∈ hits, ¬hit a b (smallRankHigh0225 a b r)) →
    GridSpan a b (smallRankHigh0225 a b r) r

theorem finite_rank_box_inputs_iff0450 (hits : List Scope) :
    SevenFiniteLeafInputs0450 (orderedRankTopGuard0411 hits) ↔
      FiniteRankBoxInputs0450 hits := by
  constructor
  · intro h a b r ha hb hr hE hne hbox hl hd hcuts
    obtain ⟨hs,he⟩ := rank_top_window_strict0338 ha hb hr hE hne
    have hp := ((ordered_rank_top_scope_exact0338 hs hr hE he rfl hits).mpr hcuts).1
    have hguard : orderedRankTopGuard0411 hits a b (smallRankHigh0225 a b r) :=
      ⟨hp,by rw [he]⟩
    have hreg : FiniteLeafRegion0450 a b := by
      rcases hbox with ⟨ha,hA,hb,_⟩|⟨ha,hA,hB,_,_⟩|⟨ha,hA,_,hB,_,_⟩
      · exact .inl ⟨ha,hA,hb⟩
      · exact .inr ⟨ha,hA,by omega⟩
      · exact .inr ⟨ha,hA,hB⟩
    have hdef : 3*b<deficit a b (smallRankHigh0225 a b r) := by
      unfold deficit
      rwa [he]
    have hg := h hs hguard hl hdef hreg
    rwa [he] at hg
  · intro h a b c hs hg hl hd hreg
    let r := expected a b c
    have hRange : 0<r ∧ r<a*b := strict_rank_range0143 hs
    have hwin := (strict_rank_window_all0258 hs.first hs.ordered₁
      hRange.1 hRange.2).mp ⟨hs,rfl⟩
    have hcap := rank_top_cap_any0225 hs hRange.1 hRange.2 rfl hg.2
      (hits.foldl afterHit full)
    have hcuts := (ordered_rank_top_scope_exact0338 hs hRange.1 hRange.2 rfl hg.2 hits).mp ⟨hg.1,hcap⟩
    have hbox : FiniteRankBox0450 a b r := finite_leaf_rank_bounds0450 hs hd hreg
    have ht : c=smallRankHigh0225 a b r := hg.2
    have hdef : 3*b<a*b-r := hd
    have H := h a b r hs.first hs.ordered₁ hRange.1 hRange.2
      (hwin.1.trans hwin.2) hbox (by rwa [←ht]) hdef (by rw [←ht]; exact hcuts)
    change GridSpan a b c r
    rwa [←ht] at H

theorem official_p31_iff_bounded_rank_inputs0450 :
    H3Exact ↔
      RemainingUnboundedLeafInputs0450 (orderedRankTopGuard0411 p31OrderedHits0411) ∧
      FiniteRankBoxInputs0450 p31OrderedHits0411 :=
  official_p31_iff_finite_boxes0450.trans (and_congr_right fun _ => finite_rank_box_inputs_iff0450 _)

#print axioms finite_rank_box_inputs_iff0450
#print axioms official_p31_iff_bounded_rank_inputs0450
end RectangularH3.Backwards107
