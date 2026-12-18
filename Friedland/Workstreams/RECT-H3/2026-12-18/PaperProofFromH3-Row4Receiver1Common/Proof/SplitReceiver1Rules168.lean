import SplitReceiver1UnitTable168
namespace RectangularH3.SmallWide.Split168

def r1Rule13 (m e : ℕ) : Prop :=
  (513≤m ∧ m<528 ∧ 513≤e ∧ e<528 ∧ m≠e ∧
    (31465216 : ℕ).testBit (min m e-513)=true) ∨
  (528≤m ∧ m<e ∧ e<538 ∧ (31465216 : ℕ).testBit (m-513)=true)

def r1Rule14 (m e : ℕ) : Prop :=
  (553≤m ∧ m<567 ∧ 553≤e ∧ e<567 ∧ m≠e ∧
    (57679808 : ℕ).testBit (min m e-553)=false) ∨
  (579≤m ∧ m<593 ∧ 579≤e ∧ e<593 ∧ m≠e) ∨
  (567≤m ∧ m<e ∧ e<579 ∧ (57679808 : ℕ).testBit (m-553)=false)

def r1Rule (m e : ℕ) : Prop := m=e ∨ r1Rule13 m e ∨ r1Rule14 m e

instance (m e : ℕ) : Decidable (r1Rule m e) := by
  unfold r1Rule r1Rule13 r1Rule14
  infer_instance

end RectangularH3.SmallWide.Split168
