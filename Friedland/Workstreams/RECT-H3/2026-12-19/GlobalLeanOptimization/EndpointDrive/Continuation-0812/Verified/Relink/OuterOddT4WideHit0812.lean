import OuterOddT4GenericRoster0812
import EarlyRoundingExact0058
import OfficialPureNumericRoster1858

namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped Nat

/-- This is the exact rank of the odd fourth diagonal when the width is
at least twice the square of the odd first axis. No finite bound on h. -/
theorem odd_four_wide_rank0711 {h m : ℕ} (hh : 12≤h)
    (hb : 2*(OuterOddT4.A h*OuterOddT4.A h)≤2*m+1) :
    expected (OuterOddT4.A h) (2*m+1) (2*m+OuterOddT4.A h+3)=
      OuterOddT4.A h*m+3*h+2 := by
  let a := OuterOddT4.A h
  let b := 2*m+1
  let r := a*m+3*h+2
  have ha : 4≤a := by dsimp [a,OuterOddT4.A]; omega
  have h2 : 2*(a*a)≤b := hb
  have hab : a≤b := by
    have hh' := Nat.mul_le_mul_left a (show 1≤a by omega)
    simp only [Nat.mul_one] at hh'
    omega
  have hnum : a*(2*b+4)+3=4*r+1 := by dsimp [a,b,r,OuterOddT4.A]; ring
  have hdiv : (a*(2*b+4)+3)/4=r := by omega
  have hcorr : 4-(4*((a*(2*b+4)+3)/4)-a*(2*b+4))=2 := by rw [hdiv]; omega
  have hin : a*4*(2*a-4+4) < 2*(a+b+(a+b-2+4)-2) := by
    have hleft : a*4*(2*a-4+4)=8*(a*a) := by
      rw [show 2*a-4+4=2*a by omega]; ring
    rw [hleft]
    omega
  have he := (early_rounding_exact0058 ha hab (by decide : 1≤(4:ℕ))).mpr
    (by rw [hcorr]; exact hin)
  rw [hdiv] at he
  have hc : a+b-2+4=2*m+a+3 := by dsimp [b]; omega
  rw [hc] at he
  exact he

/-- All widths satisfying the genuine generalized roster budget are already
covered by the existing pure-numeric cut, not a new cut. -/
theorem odd_four_wide_old_hit0711 {h m : ℕ} (hh : 12≤h)
    (hm : 100*h≤m)
    (hb : 2*(OuterOddT4.A h*OuterOddT4.A h)≤2*m+1) :
    pureNumericRosterHit1858 (OuterOddT4.A h) (2*m+1) (2*m+OuterOddT4.A h+3) := by
  unfold pureNumericRosterHit1858
  rw [odd_four_wide_rank0711 hh hb]
  exact OuterOddT4.outer_odd_t4_roster_generic0711 hh hm

theorem odd_four_wide_grid0711 {h m : ℕ} (hh : 12≤h)
    (hm : 100*h≤m)
    (hb : 2*(OuterOddT4.A h*OuterOddT4.A h)≤2*m+1) :
    GridSpan (OuterOddT4.A h) (2*m+1) (2*m+OuterOddT4.A h+3)
      (expected (OuterOddT4.A h) (2*m+1) (2*m+OuterOddT4.A h+3)) := by
  rw [odd_four_wide_rank0711 hh hb]
  exact OuterOddT4.outer_odd_t4_grid_generic0711 hh hm

#print axioms odd_four_wide_old_hit0711
#print axioms odd_four_wide_grid0711
end RectangularH3.Backwards107
