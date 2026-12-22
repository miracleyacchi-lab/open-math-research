import CenteredMomentCapAudit
namespace RectangularH3.Centered.Histogram
open scoped BigOperators

def momentCapCheck (e m n W Z TW TZ K : Nat) : Bool :=
  decide (∀ i : Fin (K+2), momentBound e m W TW i.val +
    momentBound e n Z TZ (K+1-i.val) ≤ e)

theorem paddedCount_of_momentCapCheck {m n e W Z TW TZ K : Nat}
    (w : Fin m → Nat) (z : Fin n → Nat)
    (hw : ∀ i, w i ≤ W) (hz : ∀ i, z i ≤ Z)
    (hsw : (∑ i, (w i-1)) ≤ TW) (hsz : (∑ i, (z i-1)) ≤ TZ)
    (ok : momentCapCheck e m n W Z TW TZ K = true) :
    ∀ t ≤ K+1, paddedCount e w t + paddedCount e z (K+1-t) ≤ e := by
  simp only [momentCapCheck,decide_eq_true_eq] at ok
  apply paddedCount_of_momentBounds w z hw hz hsw hsz
  intro t ht
  exact ok ⟨t,by omega⟩
#print axioms paddedCount_of_momentCapCheck
end RectangularH3.Centered.Histogram
