import EarlyRoundingExact0058
namespace RectangularH3

theorem expected_even_four_two0058 {m : Nat} (hm : 7≤m) :
    expected 4 (2*m) (2*m+4)=4*m+2 := by
  have hu : 4*((4*(2*(2*m)+2)+3)/4)-4*(2*(2*m)+2)=0 := by omega
  have h := (early_rounding_exact0058 (a:=4) (b:=2*m) (t:=2)
    (by omega) (by omega) (by omega)).mpr (by rw [hu]; omega)
  rw [show 4+2*m-2+2=2*m+4 by omega] at h
  exact h.trans (by omega)

theorem expected_even_six_two0058 {m : Nat} (hm : 7≤m) :
    expected 6 (2*m) (2*m+6)=6*m+3 := by
  have hu : 4*((6*(2*(2*m)+2)+3)/4)-6*(2*(2*m)+2)=0 := by omega
  have h := (early_rounding_exact0058 (a:=6) (b:=2*m) (t:=2)
    (by omega) (by omega) (by omega)).mpr (by rw [hu]; omega)
  rw [show 6+2*m-2+2=2*m+6 by omega] at h
  exact h.trans (by omega)

#print axioms expected_even_four_two0058
#print axioms expected_even_six_two0058
end RectangularH3
