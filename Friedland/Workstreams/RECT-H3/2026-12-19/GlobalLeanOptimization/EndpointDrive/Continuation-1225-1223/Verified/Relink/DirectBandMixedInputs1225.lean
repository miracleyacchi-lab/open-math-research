import SmallDeficitBandConsumer1225
import RankBoxMixedResidual1140
namespace RectangularH3.Backwards107

/-- The six unbounded conditions in the final consumer are unchanged
except that the small-deficit obligation explicitly omits the proven BAND
singleton.  The three finite boxes retain their original rank window. -/
def DirectUnboundedBandResidual1225 (Q : Scope) : Prop :=
  (∀ {a b c}, Strict a b c → Q a b c → c≤L a b+4 →
    GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b →
    ¬band91Hit0013 a b c → GridSpan a b c (expected a b c)) ∧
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

theorem direct_unbounded_band_residual_iff1225 (Q : Scope) :
    DirectUnboundedInputs0711 Q ↔ DirectUnboundedBandResidual1225 Q := by
  constructor
  · intro ⟨he,hd,hf,hl,hw,ho⟩
    exact ⟨he,(small_deficit_leaf_without_band_iff1225 Q).mp @hd,hf,hl,hw,ho⟩
  · intro ⟨he,hd,hf,hl,hw,ho⟩
    exact direct_unbounded_small_deficit_band_discharge1225 Q @he @hd @hf @hl @hw @ho

/-- Both heavy proofs are really used, in a native leaf environment.
The original Scope is neither rewritten nor assumed to be nonempty.
This is not a new official root. -/
theorem direct_boxes_band_mixed_residual_iff1225 (P : Scope) :
    (DirectUnboundedInputs0711 (ScopeRankTopGuard0711 P) ∧
      DirectFiniteRankBoxInputs0711 P) ↔
    (DirectUnboundedBandResidual1225 (ScopeRankTopGuard0711 P) ∧
      DirectFiniteMixedResidual1140 P) :=
  and_congr (direct_unbounded_band_residual_iff1225 _)
    (direct_finite_box_iff_mixed_residual1140 P)

#print axioms direct_unbounded_band_residual_iff1225
#print axioms direct_boxes_band_mixed_residual_iff1225
end RectangularH3.Backwards107
