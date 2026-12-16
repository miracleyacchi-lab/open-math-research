import TenOddSixFull24
import TenOddSixRoster24
import TenEvenFour23

/-! Complete the Wave24 last-key deletion, using the existing parity
theorem at its actual terminal value. No second rank search is necessary. -/
namespace RectangularH3.SubmissionWave25
open SubmissionWave21 SubmissionWave23 SubmissionWave24

abbrev tenRoster25 := dropKey after_10_10_1_3_4_and_11_6 29 6

theorem ten_tail_drop25 :
    (∀ b u, (b,u)∈after_10_10_1_3_4_and_11_6 →
      GridSpan 10 b (b+u) (expected 10 b (b+u))) ↔
    (∀ b u, (b,u)∈tenRoster25 → GridSpan 10 b (b+u) (expected 10 b (b+u))) :=
  seed_list_drop_iff (ten_odd_six_all (b:=29) (by decide) (by decide))

theorem ten_roster25 :
    (∀ b u, (b,u)∈TenPrior → GridSpan 10 b (b+u) (expected 10 b (b+u))) ↔
    (∀ b u, (b,u)∈tenRoster25 → GridSpan 10 b (b+u) (expected 10 b (b+u))) :=
  ten_fourth_key.trans (SubmissionWave24.ten_odd_six_key.trans ten_tail_drop25)

theorem ten_roster25_length : tenRoster25.length = 29 := by decide +kernel

#print axioms ten_tail_drop25
#print axioms ten_roster25
#print axioms ten_roster25_length
end RectangularH3.SubmissionWave25
