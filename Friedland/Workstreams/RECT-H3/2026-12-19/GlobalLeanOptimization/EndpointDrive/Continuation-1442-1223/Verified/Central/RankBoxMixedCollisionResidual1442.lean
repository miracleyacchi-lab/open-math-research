import RankBoxMixedResidual1140
import MixedCollisionShortArithmeticGrid1442

namespace RectangularH3.Backwards107

/-- The original true top obligations (not all formats in a geometric
candidate catalogue) after both the accepted noncollision short mixed
construction and the actual collision short construction. No singleton
cut and no assumption of an inhabited new difference. -/
def DirectFiniteMixedCollisionResidual1442 (P : Scope) : Prop :=
  ∀ a b r : ℕ, 4≤a → a≤b → 0<r → r<a*b →
    smallRankLow0225 a b r≤smallRankHigh0225 a b r →
    DirectFiniteRankBox0711 a b r →
    L a b+5≤smallRankHigh0225 a b r →
    3*b<a*b-r →
    P a b (smallRankHigh0225 a b r) →
    ¬mixedShortHit0853 a b (smallRankHigh0225 a b r) →
    ¬mixedCollisionShortHit1225 a b (smallRankHigh0225 a b r) →
    GridSpan a b (smallRankHigh0225 a b r) r

theorem direct_finite_mixed_iff_collision_residual1442 (P : Scope) :
    DirectFiniteMixedResidual1140 P ↔ DirectFiniteMixedCollisionResidual1442 P := by
  constructor
  · intro h a b r ha hb hr hE hne hbox hl hd hp hm _
    exact h a b r ha hb hr hE hne hbox hl hd hp hm
  · intro h a b r ha hb hr hE hne hbox hl hd hp hm
    by_cases hc : mixedCollisionShortHit1225 a b (smallRankHigh0225 a b r)
    · obtain ⟨_,he⟩ := direct_rank_top_window0711 ha hb hr hE hne
      have hg := grid_of_mixed_collision_short_hit1442 hc
      rwa [he] at hg
    · exact h a b r ha hb hr hE hne hbox hl hd hp hm hc

theorem direct_finite_box_iff_mixed_collision_residual1442 (P : Scope) :
    DirectFiniteRankBoxInputs0711 P ↔ DirectFiniteMixedCollisionResidual1442 P :=
  (direct_finite_box_iff_mixed_residual1140 P).trans
    (direct_finite_mixed_iff_collision_residual1442 P)

#print axioms direct_finite_mixed_iff_collision_residual1442
#print axioms direct_finite_box_iff_mixed_collision_residual1442
end RectangularH3.Backwards107
