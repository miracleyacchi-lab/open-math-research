import SplitPilotUnit0_162

namespace RectangularH3.SmallWide.Split165
noncomputable section

/-- Computable local coordinates and receipt checks. Core and plain
tickets take the ink of the earlier of their two physical labels; a
tail ticket takes the ink of its earlier middle mark. -/
def rule12 (m e : ℕ) : Prop :=
  ((474≤m ∧ m<488 ∧ 474≤e ∧ e<488 ∧ m≠e ∧
    (14688000 : ℕ).testBit (min m e-474)=true) ∨
  (488≤m ∧ m<e ∧ e<499 ∧ (14688000 : ℕ).testBit (m-474)=true))

def rule13 (m e : ℕ) : Prop :=
  ((((513≤m ∧ m<528 ∧ 513≤e ∧ e<528) ∨
     (538≤m ∧ m<553 ∧ 538≤e ∧ e<553)) ∧ m≠e ∧
    (31465216 : ℕ).testBit (min m e-513)=false) ∨
  (528≤m ∧ m<e ∧ e<538 ∧ (31465216 : ℕ).testBit (m-513)=false))

def unitRule (m e : ℕ) : Prop := m=e ∨ rule12 m e ∨ rule13 m e

instance (m e : ℕ) : Decidable (unitRule m e) := by
  unfold unitRule rule12 rule13
  infer_instance

end
end RectangularH3.SmallWide.Split165
