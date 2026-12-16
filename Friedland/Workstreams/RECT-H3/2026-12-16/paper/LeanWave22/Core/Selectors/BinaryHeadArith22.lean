import Init.Data.Nat.Lemmas
import Lean.Elab.Tactic.Omega

namespace RectangularH3.ShortPencil.Steiner

/-- The largest odd exponent allowed by a head cap, computed without
searching through all candidate point counts. -/
def binaryExponent (cap : Nat) : Nat :=
  let j := (cap+1).log2
  if j%2=0 then j-1 else j

def binaryHead (cap : Nat) : Nat := 2^(binaryExponent cap)-1

theorem allowed_exponent_le {cap j : Nat} (hj : j%2=1) (hc : 2^j-1≤cap) :
    j≤binaryExponent cap := by
  have hpos : 0<2^j := Nat.two_pow_pos _
  have he : 2^j≤cap+1 := by omega
  have hl := (Nat.le_log2 (by omega : cap+1≠0)).mpr he
  unfold binaryExponent
  dsimp only
  split <;> omega

theorem binary_head_le_cap (cap : Nat) : binaryHead cap≤cap := by
  have hp : binaryExponent cap≤(cap+1).log2 := by
    unfold binaryExponent
    dsimp only
    split <;> omega
  have hm := Nat.pow_le_pow_right Nat.zero_lt_two hp
  have hk := Nat.log2_self_le (by omega : cap+1≠0)
  unfold binaryHead
  omega

theorem binary_head_max {cap j : Nat} (hj : j%2=1) (hc : 2^j-1≤cap) :
    2^j-1≤binaryHead cap :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right Nat.zero_lt_two (allowed_exponent_le hj hc)) 1

theorem binary_exponent_valid {cap : Nat} (hc : 7≤cap) :
    3≤binaryExponent cap ∧ binaryExponent cap%2=1 := by
  have h₀ : 3≤binaryExponent cap :=
    allowed_exponent_le (j:=3) (by decide) (by change 7≤cap; exact hc)
  refine ⟨h₀, ?_⟩
  have hl : 3≤(cap+1).log2 := (Nat.le_log2 (by omega : cap+1≠0)).mpr (by change 8≤cap+1; omega)
  unfold binaryExponent
  dsimp only
  split <;> omega

#print axioms allowed_exponent_le
#print axioms binary_head_max
#print axioms binary_exponent_valid
end RectangularH3.ShortPencil.Steiner
