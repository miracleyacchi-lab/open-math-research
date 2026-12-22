import FiveGapTwoRank0534
import SmallDeficitCanonical0225

namespace RectangularH3.Backwards107

/-- Every sufficiently wide member of the new family is an actual rank-top
in the non-saturated small-deficit regime, independently of whether a
particular ancestor has already excluded it. -/
theorem five_gap_two_odd_rank_top0534 {m : ℕ} (hm : 6≤m) :
    Strict 5 (2*m+1) (2*m+3) ∧
    2*m+3=smallRankHigh0225 5 (2*m+1) (5*m+2) ∧
    deficit 5 (2*m+1) (2*m+3)=2*L 5 (2*m+1)+(m-5) ∧
    deficit 5 (2*m+1) (2*m+3)≤3*(2*m+1) := by
  have hR := expected_five_gap_two_odd0534 (by omega : 2≤m)
  have hL : L 5 (2*m+1)=2*m+4 := by unfold L;omega
  have hE : 5*(2*m+1)-(5*m+2)=5*m+3 := by omega
  have hD : (5*m+2)*(2*m+4)/(5*m+3)=2*m+3 := by
    have hp : 0<5*m+3 := by omega
    apply Nat.le_antisymm
    · have h : (5*m+2)*(2*m+4)/(5*m+3)<2*m+4 :=
        (Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith only [hm])
      omega
    · apply (Nat.le_div_iff_mul_le hp).mpr
      nlinarith only [hm]
  have hUpper : 2*m+3≤Upper 5 (2*m+1)-1 := by unfold Upper;omega
  refine ⟨⟨by omega,by omega,by omega,by unfold Upper;omega⟩,?_,?_,?_⟩
  · unfold smallRankHigh0225
    rw [hL,hE,hD,min_eq_right hUpper]
  · unfold deficit
    rw [hR,hE,hL]
    omega
  · unfold deficit
    rw [hR,hE]
    omega

#print axioms five_gap_two_odd_rank_top0534
end RectangularH3.Backwards107
