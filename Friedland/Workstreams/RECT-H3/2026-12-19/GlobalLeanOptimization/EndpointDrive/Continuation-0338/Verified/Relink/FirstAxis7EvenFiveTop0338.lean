import FirstAxis7EvenFiveRank0338
import SmallDeficitCanonical0225
namespace RectangularH3.Backwards107
theorem seven_even_five_rank_top0338 {m : ℕ} (hm : 41≤m) :
    2*m+10=smallRankHigh0225 7 (2*m) (expected 7 (2*m) (2*m+10)) := by
  rw [expected_seven_even_five0338 hm]
  unfold smallRankHigh0225 L Upper
  have hE : 7*(2*m)-(7*m+9)=7*m-9 := by omega
  rw [hE,show 7+2*m-2=2*m+5 by omega]
  have hPos : 0<7*m-9 := by omega
  have hRe : (7*m-9)+9=7*m := by omega
  have h₁ : (7*m+9)*(2*m+5)≥(2*m+10)*(7*m-9) := by nlinarith only [hm,hRe]
  have h₂ : (7*m+9)*(2*m+5)<(2*m+11)*(7*m-9) := by nlinarith only [hm,hRe]
  have hdiv : (7*m+9)*(2*m+5)/(7*m-9)=2*m+10 :=
    Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hPos).mpr (by simpa only [Nat.add_assoc] using h₂)))
      ((Nat.le_div_iff_mul_le hPos).mpr h₁)
  rw [hdiv,min_eq_right]
  omega
#print axioms seven_even_five_rank_top0338
end RectangularH3.Backwards107
