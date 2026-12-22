import EarlyRoundingExact0058
namespace RectangularH3

theorem expected_even_five_short0058 {m : Nat} (hm : 8≤m) :
    expected 5 (2*m) (2*m+4)=5*m+2 := by
  have hu : 4*((5*(2*(2*m)+1)+3)/4)-5*(2*(2*m)+1)=3 := by omega
  have h := (early_rounding_exact0058 (a:=5) (b:=2*m) (t:=1) (by omega) (by omega) (by omega)).mpr (by
    rw [hu]
    omega)
  rw [show 5+2*m-2+1=2*m+4 by omega] at h
  exact h.trans (by omega)

theorem expected_even_six_short0058 {m : Nat} (hm : 7≤m) :
    expected 6 (2*m) (2*m+5)=6*m+2 := by
  have hu : 4*((6*(2*(2*m)+1)+3)/4)-6*(2*(2*m)+1)=2 := by omega
  have h := (early_rounding_exact0058 (a:=6) (b:=2*m) (t:=1) (by omega) (by omega) (by omega)).mpr (by
    rw [hu]
    omega)
  rw [show 6+2*m-2+1=2*m+5 by omega] at h
  exact h.trans (by omega)

#print axioms expected_even_five_short0058
#print axioms expected_even_six_short0058
end RectangularH3
