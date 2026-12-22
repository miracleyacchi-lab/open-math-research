import SmallDeficitExactE0258
namespace RectangularH3.Backwards107

theorem five_all_width_small_deficit0711 {b c : ℕ} (hs : Strict 5 b c) :
    deficit 5 b c≤3*b := by
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  have hl : L 5 b=b+3 := by unfold L;omega
  rw [deficit_eq_floor0258 hs,hl]
  have hp : 0<b+3+c := by omega
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  have h : 5*(b+3)≤3*(b+3+c) := by omega
  have hm := Nat.mul_le_mul_right b h
  calc
    5*b*(b+3) = (5*(b+3))*b := by ring
    _ ≤ (3*(b+3+c))*b := hm
    _ < (3*b+1)*(b+3+c) := by
      rw [Nat.add_mul,one_mul]
      have he : 3*(b+3+c)*b=3*b*(b+3+c) := by ring
      omega

theorem expected_five_gap_four_even_short0711 {m : ℕ} (hm : 3≤m) (hM : m≤7) :
    expected 5 (2*m) (2*m+4)=5*m+1 := by
  unfold expected
  rw [show 5+2*m+(2*m+4)-2=4*m+7 by omega]
  apply (ceil_eq_iff (show 0<4*m+7 by omega) (show 0<5*m+1 by omega)).mpr
  rw [show 5*m+1-1=5*m by omega]
  constructor <;> nlinarith only [hm,hM]

theorem expected_five_gap_four_even_wide0711 {m : ℕ} (hm : 8≤m) :
    expected 5 (2*m) (2*m+4)=5*m+2 := by
  unfold expected
  rw [show 5+2*m+(2*m+4)-2=4*m+7 by omega]
  apply (ceil_eq_iff (show 0<4*m+7 by omega) (show 0<5*m+2 by omega)).mpr
  rw [show 5*m+2-1=5*m+1 by omega]
  constructor <;> nlinarith only [hm]

theorem expected_five_gap_four_odd0711 {m : ℕ} (hm : 2≤m) :
    expected 5 (2*m+1) (2*m+5)=5*m+4 := by
  unfold expected
  rw [show 5+(2*m+1)+(2*m+5)-2=4*m+9 by omega]
  apply (ceil_eq_iff (show 0<4*m+9 by omega) (show 0<5*m+4 by omega)).mpr
  rw [show 5*m+4-1=5*m+3 by omega]
  constructor <;> nlinarith only [hm]

#print axioms five_all_width_small_deficit0711
#print axioms expected_five_gap_four_even_short0711
#print axioms expected_five_gap_four_even_wide0711
#print axioms expected_five_gap_four_odd0711
end RectangularH3.Backwards107
