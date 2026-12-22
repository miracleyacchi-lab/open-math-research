import FiveBottomRank0338
namespace RectangularH3

theorem expected_five_gap_three_even0615 {m : ℕ} (hm : 3≤m) :
    expected 5 (2*m) (2*m+3)=5*m := by
  unfold expected
  rw [show 5+2*m+(2*m+3)-2=4*m+6 by omega]
  apply (ceil_eq_iff (show 0<4*m+6 by omega) (show 0<5*m by omega)).mpr
  have h : 5*m-1+1=5*m := by omega
  constructor <;> nlinarith only [hm,h]

theorem expected_five_gap_three_odd0615 {m : ℕ} (hm : 2≤m) :
    expected 5 (2*m+1) (2*m+4)=5*m+3 := by
  unfold expected
  rw [show 5+(2*m+1)+(2*m+4)-2=4*m+8 by omega]
  apply (ceil_eq_iff (show 0<4*m+8 by omega) (show 0<5*m+3 by omega)).mpr
  rw [show 5*m+3-1=5*m+2 by omega]
  constructor <;> nlinarith only [hm]

#print axioms expected_five_gap_three_even0615
#print axioms expected_five_gap_three_odd0615
end RectangularH3
