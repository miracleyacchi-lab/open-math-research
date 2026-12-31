import ClaudeCentralPort
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.ClaudeU2
set_option Elab.async false

/-- The fixed U2 scope. -/
abbrev S0 : Scope := U2Sector40.trim1112 (tail1098 U2Sector40.bounds1086
  U2Sector40.region1086 U2Sector40.further1094)

/-- The a=7 thin family (G1): exactly the gap between the two existing
realizations of Theorem 7.18 at a=7 (E+4<2b: SmallWThin.seven; 2b+16≤E: BlockZ). -/
def G1Band (a b c : ℕ) : Prop :=
  a = 7 ∧ 2 * b ≤ deficit a b c + 4 ∧ deficit a b c ≤ 2 * b + 15

/-- Integration: once Duet's `CentralV24` and a proof of the port on the
remaining scope (`after1330`) are available, the fixed U2 target follows
with no further hypothesis.  `claudeU2Closed` is this theorem applied to
those two inputs. -/
theorem claudeU2Closed_of (hC : CentralV24) (hRest : secondPort1113 (after1330 S)) :
    secondPort1113 (after1267 S) :=
  (r1330_of_central hC).mpr hRest

/-- The same with G1 split off as a separate input. -/
def after1331 (S:Scope) : Scope := rest1160 G1Band (after1330 S)

theorem claudeU2Closed_of3 (hC : CentralV24)
    (hG1 : ∀ {a b c : ℕ}, Strict a b c → G1Band a b c → GridSpan a b c (expected a b c))
    (hRest : secondPort1113 (after1331 S)) :
    secondPort1113 (after1267 S) :=
  (r1330_of_central hC).mpr ((portRest (fun st p _ => hG1 st p)).mpr hRest)

#print axioms claudeU2Closed_of
#print axioms claudeU2Closed_of3
end RectangularH3.ClaudeU2

namespace RectangularH3.ClaudeU2
/-- The scope `S` used throughout is the fixed U2 scope. -/
theorem S_eq_S0 : S = S0 := rfl
end RectangularH3.ClaudeU2
