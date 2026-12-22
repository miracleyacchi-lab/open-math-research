import Plateau
namespace RectangularH3.EarlyTransport46.LowerOdd0143
open scoped Nat

theorem expected_odd_even_boundary0143 {h m : ℕ} (hh : 3≤h) :
    expected (2*h+1) (2*m+1) (2*m+2*h)=((2*h+1)*m+(h+1)) := by
  let a := 2*h+1
  let b := 2*m+1
  let c := 2*m+2*h
  let r := a*m+(h+1)
  have hc : 0<c := by dsimp [c];omega
  have hr : 0<r := by dsimp [r];omega
  have hD : a+b+c-2=2*c := by dsimp [a,b,c];omega
  have hR : 2*r=a*b+1 := by dsimp [a,b,r];ring
  change expected a b c=r
  unfold expected
  rw [hD,ceil_eq_iff (by omega : 0<2*c) hr]
  constructor
  · calc
      _=c*(2*(r-1)) := by ring
      _<c*(a*b) := Nat.mul_lt_mul_of_pos_left (by omega) hc
      _=a*b*c := by ring
  · calc
      _=c*(a*b) := by ring
      _≤c*(2*r) := Nat.mul_le_mul_left _ (by omega)
      _=(2*c)*r := by ring

#print axioms expected_odd_even_boundary0143
end RectangularH3.EarlyTransport46.LowerOdd0143
