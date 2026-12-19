import CenteredMomentReceiptAudit

namespace RectangularH3.Centered.Histogram
open scoped BigOperators

def capacityBySizes (m n e K W Z : Nat) : Bool :=
  decide (m≤e ∧ n≤e ∧ max W Z≤K ∧ (m+n≤e ∨ W+Z≤K))

def capacityByBounds (m n e K W Z T U : Nat) : Bool :=
  capacityBySizes m n e K W Z || momentCapCheck e m n W Z T U K

/-- Certify either capacity route before choosing a mask. The moment route
can use the actual packet delivery budget, not a computed histogram. -/
theorem paddedCount_of_capacityByBounds {m n e K W Z T U : Nat}
    (w : Fin m → Nat) (z : Fin n → Nat)
    (hw : ∀ i, w i≤W) (hz : ∀ i, z i≤Z)
    (hT : (∑ i, (w i-1))≤T) (hU : (∑ i, (z i-1))≤U)
    (h : capacityByBounds m n e K W Z T U=true) :
    ∀ t≤K+1, paddedCount e w t + paddedCount e z (K+1-t)≤e := by
  simp only [capacityByBounds,Bool.or_eq_true,capacityBySizes,decide_eq_true_eq] at h
  rcases h with ⟨hm,hn,hmax,hsep⟩ | hc
  · exact paddedCount_of_uniformCap w z hm hn hw hz hmax hsep
  · exact paddedCount_of_momentCapCheck w z hw hz hT hU hc

#print axioms paddedCount_of_capacityByBounds
end RectangularH3.Centered.Histogram
