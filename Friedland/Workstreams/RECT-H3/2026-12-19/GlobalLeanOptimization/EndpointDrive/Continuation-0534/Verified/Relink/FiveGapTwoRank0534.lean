import FiveBottomRank0338
namespace RectangularH3

theorem expected_five_gap_two_odd0534 {m : ℕ} (hm : 2≤m) :
    expected 5 (2*m+1) (2*m+3)=5*m+2 := by
  unfold expected
  rw [show 5+(2*m+1)+(2*m+3)-2=4*m+7 by omega]
  apply (ceil_eq_iff (show 0<4*m+7 by omega) (show 0<5*m+2 by omega)).mpr
  rw [show 5*m+2-1=5*m+1 by omega]
  constructor <;> nlinarith only [hm]

#print axioms expected_five_gap_two_odd0534
end RectangularH3
