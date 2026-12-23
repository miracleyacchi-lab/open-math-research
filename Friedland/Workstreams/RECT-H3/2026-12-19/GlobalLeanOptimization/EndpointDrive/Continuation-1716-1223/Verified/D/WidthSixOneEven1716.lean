-- Actual even-width tail consumer of the accepted 6,20,21 base.
import Partial62021Grid1630
import WidthExceptionGrid1405
namespace RectangularH3.WidthStep
open scoped Nat

theorem expected_six_short_one_before1630 {b:ℕ} (hb : 6≤b) (ht : b<20) :
    expected 6 b (b+1)=3*b-3 := by
  have hbZ : (6:ℤ)≤b := by exact_mod_cast hb
  have htZ : (b:ℤ)<20 := by exact_mod_cast ht
  have hD : 6+b+(b+1)-2=2*b+5 := by omega
  change 6*b*(b+1) ⌈/⌉ (6+b+(b+1)-2)=_
  rw [hD,ceil_eq_iff (by omega : 0<2*b+5) (by omega : 0<3*b-3)]
  constructor
  · apply Int.ofNat_lt.mp
    push_cast [Nat.cast_sub (show 3≤3*b by omega),
      Nat.cast_sub (show 1≤3*b-3 by omega)]
    nlinarith
  · apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (show 3≤3*b by omega)]
    nlinarith

theorem expected_six_short_one_tail1630 {b:ℕ} (hb : 20≤b) :
    expected 6 b (b+1)=3*b-4 := by
  have hbZ : (20:ℤ)≤b := by exact_mod_cast hb
  have hD : 6+b+(b+1)-2=2*b+5 := by omega
  change 6*b*(b+1) ⌈/⌉ (6+b+(b+1)-2)=_
  rw [hD,ceil_eq_iff (by omega : 0<2*b+5) (by omega : 0<3*b-4)]
  constructor
  · apply Int.ofNat_lt.mp
    push_cast [Nat.cast_sub (show 4≤3*b by omega),
      Nat.cast_sub (show 1≤3*b-4 by omega)]
    nlinarith
  · apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (show 4≤3*b by omega)]
    nlinarith

/-- Actual even tail, based at the newly accepted paper partial certificate.
The rank increases by exactly six at every parity step. -/
theorem grid_six_short_one_even_tail1716 {b:ℕ} (hb : 20≤b) (he : b%2=0) :
    GridSpan 6 b (b+1) (expected 6 b (b+1)) := by
  revert hb he
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb he
    by_cases h0 : b=20
    · subst b
      rw [show expected 6 20 21=56 by decide +kernel]
      exact ShortPaper1630.grid_6_20_21_paper1630
    have hOld := ih (b-2) (by omega) (by omega) (by omega)
    have hStep := width_short_strict_step1405 (by decide : 4≤6)
      (by omega : 6≤b-2) (by omega : b-2≤b-2+1)
      (by omega : b-2+1<6+(b-2)-2) hOld
    change GridSpan 6 (b-2+2) (b-2+1+2) (expected 6 (b-2) (b-2+1)+6) at hStep
    rw [show b-2+2=b by omega,show b-2+1+2=b+1 by omega,
      expected_six_short_one_tail1630 (by omega)] at hStep
    rw [expected_six_short_one_tail1630 hb]
    have hr : 3*(b-2)-4+6=3*b-4 := by omega
    rwa [hr] at hStep

#print axioms grid_six_short_one_even_tail1716
end RectangularH3.WidthStep
