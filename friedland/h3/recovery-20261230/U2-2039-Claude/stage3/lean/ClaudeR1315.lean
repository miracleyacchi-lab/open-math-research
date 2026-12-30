import JoinedClaudeA
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.ClaudeU2
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- The fixed hand-over scope S. -/
abbrev S : Scope :=
  U2Sector40.trim1112 (Reduction980.tail1098 U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094)

/-- `SmallAA1293.whole1293` (main) transferred and rechecked here. -/
theorem mid : midPort1293 := fun st hit => SmallW.Raw.whole1293 st hit

/-- `PayAA1314.whole1314` (main) transferred and rechecked here. -/
theorem ready : ready1315 := fun st hit => SmallW.Raw.whole1314 st hit

/-- R is equivalent to the port on the narrower scope `after1315 S`,
with no hypothesis. -/
theorem r1315 : secondPort1113 (after1267 S) ↔ secondPort1113 (after1315 S) :=
  (move1306 mid S).trans (move1315 ready S)

/-- Removing a scope predicate whose formats are grids at the rank top. -/
theorem portRest {P X:Scope}
    (h:∀ {a b c:ℕ}, Strict a b c → P a b c →
      c=smallRankHigh0225 a b (expected a b c) → GridSpan a b c (expected a b c)) :
    secondPort1113 X ↔ secondPort1113 (rest1160 P X) := by
  constructor
  · intro hx a b c st g
    exact hx st ⟨g.1.1,g.2⟩
  · intro hx a b c st g
    by_cases p:P a b c
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      exact h st p g.2
    exact hx st ⟨⟨g.1,p⟩,g.2⟩

/-- The a=5 band of V24 §7.54 / P.3 first group. -/
def band5 (a b c:ℕ) : Prop :=
  a=5 ∧ 15≤deficit a b c-L a b ∧ b<6*(deficit a b c-L a b) ∧ 5*(deficit a b c-L a b)≤4*b+8

def after1324 (S:Scope) : Scope := rest1160 band5 (after1315 S)

/-- Given the single remaining format, the band is removed from R. -/
theorem r1324 (g01:GridSpan 5 18 30 53) :
    secondPort1113 (after1267 S) ↔ secondPort1113 (after1324 S) := by
  refine r1315.trans (portRest ?_)
  intro a b c st p top
  obtain ⟨rfl,hd,lo,hi⟩:=p
  have eq:deficit 5 b c=L 5 b+(deficit 5 b c-L 5 b):=
    (Nat.add_sub_of_le (by omega)).symm
  exact SmallW.Raw.ClaudeP3.closeTop ⟨g01,SmallW.Raw.ClaudeP3.g02,SmallW.Raw.ClaudeP3.g03,
    SmallW.Raw.ClaudeP3.g04,SmallW.Raw.ClaudeP3.g05,SmallW.Raw.ClaudeP3.g06,
    SmallW.Raw.ClaudeP3.g07,SmallW.Raw.ClaudeP3.g08⟩ st eq hd lo hi top

#print axioms r1315
#print axioms portRest
#print axioms r1324
end RectangularH3.ClaudeU2
