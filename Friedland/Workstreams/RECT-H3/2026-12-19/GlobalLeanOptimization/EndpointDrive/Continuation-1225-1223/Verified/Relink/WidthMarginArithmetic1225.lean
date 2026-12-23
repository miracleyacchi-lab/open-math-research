import Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3.WidthStep
open scoped Nat

/-- Exactly the arithmetic from V24 §5.4; no geometrical witness is used. -/
theorem expected_four_lower1225 {a b c : ℕ} (ha : 4≤a) (hab : a≤b)
    (hbc : b≤c) (hc : c≤a+b-2) :
    a*(b+c-a+2) ≤ 4*expected a b c := by
  let D:=a+b+c-2
  let r:=expected a b c
  have hD : 0<D := by dsimp[D]; omega
  have hr : a*b*c≤D*r := by
    change a*b*c≤D*(a*b*c ⌈/⌉ D)
    exact (ceilDiv_le_iff_le_mul hD).mp le_rfl
  have hI : (b+c-a+2)*D ≤ 4*b*c := by
    apply Int.ofNat_le.mp
    have hz : (b+c-a+2:ℕ) = b+c+2-a := by omega
    rw [hz]
    push_cast [Nat.cast_sub (show a≤b+c+2 by omega)]
    dsimp[D]
    push_cast [Nat.cast_sub (show 2≤a+b+c by omega)]
    have hp : (0:ℤ)≤(a:ℤ)-2-((c:ℤ)-b) := by omega
    have hq : (0:ℤ)≤(a:ℤ)-2+((c:ℤ)-b) := by omega
    nlinarith [mul_nonneg hp hq]
  have hA := Nat.mul_le_mul_left a hI
  have hr4 := Nat.mul_le_mul_left 4 hr
  apply Nat.le_of_mul_le_mul_right _ hD
  change (a*(b+c-a+2))*D≤(4*r)*D
  calc
    _ = a*((b+c-a+2)*D) := by ring
    _ ≤ a*(4*b*c) := hA
    _ = 4*(a*b*c) := by ring
    _ ≤ 4*(D*r) := hr4
    _ = _ := by ring

/-- Even parity is the no-exception margin. Odd parity may lose exactly one
direction; the latter needs the genuine perturbation of V24 §5.5–7. -/
theorem expected_even_margin1225 {a b c : ℕ} (ha : 4≤a) (hab : a≤b)
    (hbc : b≤c) (hc : c≤a+b-2) (he : (b+c-a+2)%2=0) :
    b+c-2*(2*expected a b c/a)≤a-2 := by
  let n:=(b+c-a+2)/2
  have hN : 2*n=b+c-a+2 := by dsimp[n]; omega
  have hI:=expected_four_lower1225 ha hab hbc hc
  have hMul : a*n≤2*expected a b c := by
    have hh : 2*(a*n)≤2*(2*expected a b c) := by
      calc
        _=a*(2*n) := by ring
        _=a*(b+c-a+2) := by rw[hN]
        _≤_ := by omega
    omega
  have hn : n≤2*expected a b c/a := (Nat.le_div_iff_mul_le (by omega : 0<a)).2 (by simpa [Nat.mul_comm] using hMul)
  omega

#print axioms expected_four_lower1225
#print axioms expected_even_margin1225
end RectangularH3.WidthStep
