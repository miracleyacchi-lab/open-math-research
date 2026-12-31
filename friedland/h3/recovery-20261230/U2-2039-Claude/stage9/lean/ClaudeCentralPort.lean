import ClaudeR1329
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.ClaudeU2
set_option Elab.async false

/-- The central region of V24 Theorem 8.8 (§§8.58–8.69, Appendix U.2–U.4)
inside the U2 residual: first side 5..8, `41 ≤ b`, third side
`L+5 ≤ c ≤ 2L-6` (i.e. `5 ≤ t ≤ L-6`), high deficit `L+b ≤ E ≤ 3b`.
This is the exact statement Duet's development should provide. -/
def CentralBand (a b c : ℕ) : Prop :=
  5 ≤ a ∧ a ≤ 8 ∧ 41 ≤ b ∧ L a b + 5 ≤ c ∧ c + 6 ≤ 2 * L a b ∧
    L a b + b ≤ deficit a b c ∧ deficit a b c ≤ 3 * b

/-- Duet's target theorem, as a proposition. -/
def CentralV24 : Prop :=
  ∀ {a b c : ℕ}, Strict a b c → CentralBand a b c → GridSpan a b c (expected a b c)

/-- After the central band is removed. -/
def after1330 (S:Scope) : Scope := rest1160 CentralBand (after1329 S)

/-- Connection: a proof of `CentralV24` removes the whole central band
from the residual, with no further hypothesis. -/
theorem r1330_of_central (h : CentralV24) :
    secondPort1113 (after1267 S) ↔ secondPort1113 (after1330 S) :=
  r1329.trans (portRest (fun st p _ => h st p))

#print axioms r1330_of_central
end RectangularH3.ClaudeU2
