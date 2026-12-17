import ActualFullOwnerPacket142
import ActualOwnerAxes142

namespace RectangularH3.FortyEight.Mixed
open Module MvPolynomial Submodule
noncomputable section
variable {a b c p n : ℕ}

/-- For the strict H3 dimensions all ordinary mark-position conditions
are automatic. The only moving input here is the actual contact bound. -/
theorem actualFullOwnerStrict142 (h : Strict a b c)
    (T : ConormalWord133 (expected a b c) a b c)
    (hT : ∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T)
    (f : Fin p ↪ Fin (expected a b c)) (ha : p ≤ a)
    (hr : b ≤ expected a b c) (hd : p+n ≤ b)
    (hD : Contact.Generic (fun z => ∀ i, n ≤ finrank ℂ (ProjectedContact133 z (eval z ∘ T) (f i)))) :
    Contact.Generic (fun z : Marks (expected a b c) a b c → ℂ =>
      ∃ U : Fin p × Fin n → PairIndex a b → ℂ,
      (∀ o, U o ∈ radical z (eval z ∘ T) (f o.1)) ∧
      LinearIndependent ℂ (fun o => (OutsideSelectedRadials133 z f).mkQ
        (pairLift (xAt z (f o.1)) (yAt z (f o.1)) (splitPair a b (U o))))) := by
  have hpa := h.first
  exact actualFullOwnerPacket142 T hT ⟨0,by omega⟩ f hr hd
    (actual_radial_open132 (c := c) (strict_radial_room132 h))
    (actualOwnerAxes142 f ha (ha.trans h.ordered₁)) hD

#print axioms actualFullOwnerStrict142
end
end RectangularH3.FortyEight.Mixed
