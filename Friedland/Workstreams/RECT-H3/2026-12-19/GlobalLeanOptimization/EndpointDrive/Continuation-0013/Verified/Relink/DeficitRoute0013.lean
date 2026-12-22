import Plateau
namespace RectangularH3
open scoped Nat

/-- Exact arithmetic gate for the existing smallDeficit leaf. This does not
assert the geometrical leaf; it replaces repeated ceiling evaluation by a
linear inequality in the last dimension on each fixed first-two-axis pair. -/
theorem small_deficit_gate0013 {a b c : Nat} (hs : Strict a b c) :
    deficit a b c ≤ 3*b ↔ (((a-3)*b-1)*L a b < (3*b+1)*c) := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  let p := (a-3)*b
  have hp : 0<p := Nat.mul_pos (by omega) (by omega)
  have hsplit : a*b=p+3*b := by
    change a*b=(a-3)*b+3*b
    rw [← Nat.add_mul]
    congr 1
    omega
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hd : 0<L a b+c := by unfold L; omega
  have hf : deficit a b c ≤ 3*b ↔ p ≤ expected a b c := by unfold deficit; omega
  rw [hf]
  have hmul : a*b*c = (p-1)*c+(3*b+1)*c := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hprod : (L a b+c)*(p-1) = (p-1)*L a b+(p-1)*c := by ring
  change p ≤ a*b*c ⌈/⌉ (a+b+c-2) ↔ (p-1)*L a b < (3*b+1)*c
  rw [hden]
  have hceil : (a*b*c ⌈/⌉ (L a b+c))≤p-1 ↔ a*b*c≤(L a b+c)*(p-1) :=
    _root_.ceilDiv_le_iff_le_mul hd
  constructor
  · intro h
    by_contra! hfail
    have : a*b*c≤(L a b+c)*(p-1) := by rw [hmul,hprod]; omega
    have := hceil.mpr this
    omega
  · intro h
    by_contra! hfail
    have hn : a*b*c≤(L a b+c)*(p-1) := hceil.mp (by omega)
    rw [hmul,hprod] at hn
    omega
#print axioms small_deficit_gate0013
end RectangularH3
