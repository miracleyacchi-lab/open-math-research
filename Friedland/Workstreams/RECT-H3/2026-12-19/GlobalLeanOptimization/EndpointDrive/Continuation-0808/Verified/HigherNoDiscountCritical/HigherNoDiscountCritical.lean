import HigherActualNoDiscountMarkRoster

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine.Literal
open Module

/-- Apply the literal original mark roster directly at the HIGHER
no-discount numerical guard, not a separately specified room bound. -/
theorem higher_no_discount_critical_roster
    {a b r E : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hE : r+E=a*b)
    (hsmall : E ≤ 2*(a+b-3)) :
    ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (marks : Bool ↪ Fin r),
      let R := radialSpan x y
      ∀ ell : Dual ℂ (Pair a b ⧸ R),
        (∀ i (u : Fin a → ℂ) (v : Fin b → ℂ),
          ell (R.mkQ (pairD (x (marks i)) u (y (marks i)) v)) = 0) →
        ell = 0 := by
  have ha' : a-2+2 = a := by omega
  have hb' : b-2+2 = b := by omega
  have hp : a*b=(a-2)*(b-2)+2*(a-2)+2*(b-2)+4 := by
    calc
      a*b = (a-2+2)*(b-2+2) := by rw [ha',hb']
      _ = _ := by ring
  exact higher_no_discount_actual_mark_roster ha hb (by omega)

#print axioms higher_no_discount_critical_roster
end RectangularH3.LowDeficit
