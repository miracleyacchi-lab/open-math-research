import ScopeDirectRankBoxes0711
import MixedShortValid1015
namespace RectangularH3.Backwards107

/-- The actual mixed native hit, not the seven-test sufficient gate,
is removed from the remaining box obligations. This is an exact
reduction for every scope; it does not assert nonempty scope or close
the remaining box complement. -/
def DirectFiniteMixedResidual1140 (P : Scope) : Prop :=
  ∀ a b r : ℕ, 4≤a → a≤b → 0<r → r<a*b →
    smallRankLow0225 a b r≤smallRankHigh0225 a b r →
    DirectFiniteRankBox0711 a b r →
    L a b+5≤smallRankHigh0225 a b r →
    3*b<a*b-r →
    P a b (smallRankHigh0225 a b r) →
    ¬mixedShortHit0853 a b (smallRankHigh0225 a b r) →
    GridSpan a b (smallRankHigh0225 a b r) r

theorem direct_finite_box_iff_mixed_residual1140 (P : Scope) :
    DirectFiniteRankBoxInputs0711 P ↔ DirectFiniteMixedResidual1140 P := by
  constructor
  · intro h a b r ha hb hr hE hne hbox hl hd hp _
    exact h a b r ha hb hr hE hne hbox hl hd hp
  · intro h a b r ha hb hr hE hne hbox hl hd hp
    by_cases hm : mixedShortHit0853 a b (smallRankHigh0225 a b r)
    · obtain ⟨hs,he⟩ := direct_rank_top_window0711 ha hb hr hE hne
      have hg := valid_mixed_short1015 hs hm
      change GridSpan a b (smallRankHigh0225 a b r) (expected a b (smallRankHigh0225 a b r)) at hg
      rwa [he] at hg
    · exact h a b r ha hb hr hE hne hbox hl hd hp hm

theorem direct_finite_mixed_residual_after_hit1140 (P : Scope) :
    DirectFiniteMixedResidual1140 P ↔
      DirectFiniteRankBoxInputs0711 (afterHit P mixedShortHit0853) := by
  constructor
  · intro h a b r ha hb hr hE hne hbox hl hd hp
    exact h a b r ha hb hr hE hne hbox hl hd hp.1 hp.2.2
  · intro h a b r ha hb hr hE hne hbox hl hd hp hm
    obtain ⟨hs,he⟩ := direct_rank_top_window0711 ha hb hr hE hne
    have hc := rank_top_cap_any0225 hs hr hE he rfl P
    exact h a b r ha hb hr hE hne hbox hl hd ⟨hp,hc,hm⟩

theorem direct_finite_box_mixed_increment1140 (P : Scope) :
    DirectFiniteRankBoxInputs0711 P ↔
      DirectFiniteRankBoxInputs0711 (afterHit P mixedShortHit0853) :=
  (direct_finite_box_iff_mixed_residual1140 P).trans
    (direct_finite_mixed_residual_after_hit1140 P)

#print axioms direct_finite_box_iff_mixed_residual1140
#print axioms direct_finite_mixed_residual_after_hit1140
#print axioms direct_finite_box_mixed_increment1140
end RectangularH3.Backwards107
