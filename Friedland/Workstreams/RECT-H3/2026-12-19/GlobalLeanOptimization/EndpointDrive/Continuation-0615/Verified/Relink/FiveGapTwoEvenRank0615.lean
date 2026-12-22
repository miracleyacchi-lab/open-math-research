import FiveBottomRank0338
namespace RectangularH3

theorem expected_five_gap_two_even0615 {m : ℕ} (hm : 5≤m) :
    expected 5 (2*m) (2*m+2)=5*m-1 := by
  unfold expected
  rw [show 5+2*m+(2*m+2)-2=4*m+5 by omega]
  apply (ceil_eq_iff (show 0<4*m+5 by omega) (show 0<5*m-1 by omega)).mpr
  rw [show 5*m-1-1=5*m-2 by omega]
  have h1 : 5*m-1+1=5*m := by omega
  have h2 : 5*m-2+2=5*m := by omega
  constructor <;> nlinarith only [hm,h1,h2]

#print axioms expected_five_gap_two_even0615
end RectangularH3
