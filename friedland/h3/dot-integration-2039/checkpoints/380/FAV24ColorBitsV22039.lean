import Packet34Arms2039
namespace RectangularH3.FA2039S
/-- A finite arbitrary indicator word, encoded in the same actual
Nat.testBit convention used by the original binary packet system. -/
def colorIndicatorBits2039 (v : ℕ→Bool) : ℕ→ℕ
| 0 => 0
| n+1 => colorIndicatorBits2039 v n ^^^ (if v n then 2^n else 0)

theorem colorIndicatorBits_read2039 (v : ℕ→Bool) (n j : ℕ) :
    (colorIndicatorBits2039 v n).testBit j=if j<n then v j else false := by
  induction n with
  | zero => simp [colorIndicatorBits2039]
  | succ n ih =>
    rw [colorIndicatorBits2039,Nat.testBit_xor,ih]
    by_cases h:j=n
    · subst j
      cases hv:v n with
      | false => simp [hv]
      | true => simp [Nat.testBit_two_pow]
    · have lt : j<n+1 ↔ j<n := by omega
      cases hv:v n with
      | false => simp [hv,Ne.symm h,lt]
      | true => simp [Nat.testBit_two_pow,Ne.symm h,lt]

#print axioms colorIndicatorBits_read2039
end RectangularH3.FA2039S
