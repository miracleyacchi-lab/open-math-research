import BoxANumeric1302
import BoxATags1225

namespace RectangularH3.Backwards107

/-- Exact equality, not an alternate classifier. The raw computation
uses the same packed source nibbles as the verified checker. -/
theorem boxANumWidth_eq1302 (a b code : ℕ) :
    boxANumWidth1302 a b code=boxAWidthCheck1225 a b code := by
  unfold boxANumWidth1302 boxAWidthCheck1225
  apply List.all_congr rfl
  intro r
  have hE : boxANumEligible1302 a b r=decide (BoxAEligible1225 a b r) := by
    apply Bool.eq_iff_iff.mpr
    simp [boxANumEligible1302,BoxAEligible1225,boxANumLo1302,boxANumHi1302,
      smallRankLow0225,smallRankHigh0225,L,Upper]
  have hP : boxANumPremise1302 a b r ((code >>> (4*r))%16)=
      decide (BoxATagPremise1225 a b r (boxATagAt1225 code r)) := by
    apply Bool.eq_iff_iff.mpr
    simp [boxANumPremise1302,BoxATagPremise1225,boxATagAt1225,boxANumHi1302,
      smallRankHigh0225,L,Upper,Nat.dvd_iff_mod_eq_zero]
    exact decide_eq_true_iff
  rw [hE,hP]
  by_cases hh : BoxAEligible1225 a b r <;> simp [hh]

theorem boxAWidth_of_num1302 {a b code : ℕ}
    (h : boxANumWidth1302 a b code=true) : boxAWidthCheck1225 a b code=true := by
  rw [←boxANumWidth_eq1302 a b code]
  exact h

#print axioms boxANumWidth_eq1302
#print axioms boxAWidth_of_num1302
end RectangularH3.Backwards107
