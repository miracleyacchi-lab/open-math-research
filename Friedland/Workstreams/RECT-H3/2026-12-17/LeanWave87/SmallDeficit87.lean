import Early45Terminal
import ShortThroughNine39
import PlateauEndpoint
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.NormNum

open scoped Nat
namespace RectangularH3.SmallDeficitArithmetic86

theorem short_axis_le_six {a b c : ℕ}
    (hab' : a≤b) (hbc : b<c) (hc : c≤a+b-2)
    (he : a*b - (a*b*c ⌈/⌉ (a+b+c-2))≤3*b) : a≤6 := by
  by_contra! ha
  have hab : 7*b ≤ a*b := Nat.mul_le_mul_right b ha
  let r := a*b - 3*b - 1
  have h₁ : a*b≤2*r := by dsimp [r]; omega
  have h₂ : 2*c≤a+b+c-2 := by omega
  have hp : 0<a+b+c-2 := by omega
  have hR : a*b*c ⌈/⌉ (a+b+c-2)≤r := by
    apply (ceilDiv_le_iff_le_mul hp).2
    calc
      a*b*c ≤ (2*r)*c := Nat.mul_le_mul_right c h₁
      _ = (2*c)*r := by rw [Nat.mul_assoc, Nat.mul_comm r c, ← Nat.mul_assoc]
      _ ≤ (a+b+c-2)*r := Nat.mul_le_mul_right r h₂
  dsimp [r] at hR
  omega

#print axioms short_axis_le_six
end RectangularH3.SmallDeficitArithmetic86

namespace RectangularH3.SmallDeficitArithmetic86

theorem short_spanAt {a b c : ℕ} (hs : Strict a b c)
    (he : deficit a b c ≤ 3*b) (hc : c ≤ L a b) : SpanAt a b c := by
  have ha : a ≤ 6 := short_axis_le_six hs.ordered₁ hs.ordered₂ hc he
  exact complex_of_grid (SubmissionWave39.short_through_nine hs (ha.trans (by decide)) hc)

#print axioms short_spanAt
end RectangularH3.SmallDeficitArithmetic86

namespace RectangularH3.SmallDeficit87

def SmallDeficitField : Prop :=
  ∀ {a b c : ℕ}, Strict a b c → deficit a b c≤3*b → SpanAt a b c

def LongSecond : Prop :=
  ∀ {a b c : ℕ}, Strict a b c → L a b<c → L a b+6<deficit a b c →
    deficit a b c≤2*b → SpanAt a b c

def LongThird : Prop :=
  ∀ {a b c : ℕ}, Strict a b c → L a b<c → L a b+6<deficit a b c →
    2*b<deficit a b c → deficit a b c≤3*b → SpanAt a b c

/-- Exactly the PaperInputs.smallDeficit type. No atlas is needed. -/
theorem exact_split : SmallDeficitField ↔ LongSecond ∧ LongThird := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro a b c hs _ _ he
      exact h hs (by omega)
    · intro a b c hs _ _ _ he
      exact h hs he
  · rintro ⟨second,third⟩ a b c hs he
    by_cases hc : c≤L a b
    · exact SmallDeficitArithmetic86.short_spanAt hs he hc
    by_cases h6 : deficit a b c≤L a b+6
    · exact complex_of_grid (AxisGraph.Many.strict_through_sixth hs h6)
    by_cases h2 : deficit a b c≤2*b
    · exact second hs (by omega) (by omega) h2
    · exact third hs (by omega) (by omega) (by omega) he

#print axioms exact_split
end RectangularH3.SmallDeficit87
