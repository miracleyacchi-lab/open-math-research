import ClaudeIntegrate
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.ClaudeU2
set_option Elab.async false

/-- The central region of V24 Theorem 8.8 exactly as stated there
(§8.56: `b ≥ 41`, `5 ≤ t = c-L ≤ L-6`), for the first sides 5..8 that occur in
the U2 residual.  No condition on the deficit: this is V24's own statement. -/
def Central88 (a b c : ℕ) : Prop :=
  5 ≤ a ∧ a ≤ 8 ∧ 41 ≤ b ∧ L a b + 5 ≤ c ∧ c + 6 ≤ 2 * L a b

def Central88V24 : Prop :=
  ∀ {a b c : ℕ}, Strict a b c → Central88 a b c → GridSpan a b c (expected a b c)

/-- The earlier interface is a special case of the V24 one. -/
theorem central_of_88 (h : Central88V24) : CentralV24 := fun st p =>
  h st ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1⟩

def after1332 (S:Scope) : Scope := rest1160 Central88 (after1329 S)

theorem r1332_of_central88 (h : Central88V24) :
    secondPort1113 (after1267 S) ↔ secondPort1113 (after1332 S) :=
  r1329.trans (portRest (fun st p _ => h st p))

/-- Integration with the V24 interface: Duet's Theorem 8.8 central region and
the port on what is left give the fixed U2 target. -/
theorem claudeU2Closed_of88 (hC : Central88V24) (hRest : secondPort1113 (after1332 S)) :
    secondPort1113 (after1267 S) :=
  (r1332_of_central88 hC).mpr hRest

#print axioms claudeU2Closed_of88
end RectangularH3.ClaudeU2
