import Mathlib.Data.Nat.Basic
namespace RectangularH3.External.G29
/-- Every tile in one bank reads the same lower-row and upper-column tapes. -/
structure PackedLeadingFactors where
  lowerRow : Fin 1103 → Nat
  upperCol : Fin 1103 → Nat

def packedLeadingDigit (t i : Nat) : Nat := (t >>> (10*i)) % 1024
def PackedLeadingFactors.L (F : PackedLeadingFactors) (i t : Fin 1103) : Nat :=
  packedLeadingDigit (F.lowerRow i) t.val
def PackedLeadingFactors.U (F : PackedLeadingFactors) (t j : Fin 1103) : Nat :=
  packedLeadingDigit (F.upperCol j) t.val

theorem packedLeadingDigit_eq_zero {t n i : Nat}
    (ht : t < 2^(10*n)) (hi : n ≤ i) : packedLeadingDigit t i = 0 := by
  have hpow : (2:Nat)^(10*n) ≤ 2^(10*i) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hi)
  rw [packedLeadingDigit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le ht hpow)]

end RectangularH3.External.G29
