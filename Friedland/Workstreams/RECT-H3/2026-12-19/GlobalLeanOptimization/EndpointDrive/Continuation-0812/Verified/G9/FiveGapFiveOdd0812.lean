import OwnerDivisorParabolicHit0812
namespace RectangularH3.Backwards107
/-- Odd middle width at gap five, above the exact parabolic threshold.
The endpoint m=2 is deliberately not claimed. -/
theorem five_gap_five_odd_spare0812 {m : ℕ} (hm : 3≤m) : allPencilSpareHit0243 5 (2*m+1) (2*m+6) := by
  have hs : Strict (2+3) (2*m+1) (2*m+4*0+2+4) := by
    refine ⟨by decide,by omega,by omega,?_⟩
    unfold Upper
    omega
  simpa using owner_divisor_odd_spare0812 (d:=2) (m:=m) (k:=0) hs (by omega)
#print axioms five_gap_five_odd_spare0812
end RectangularH3.Backwards107
