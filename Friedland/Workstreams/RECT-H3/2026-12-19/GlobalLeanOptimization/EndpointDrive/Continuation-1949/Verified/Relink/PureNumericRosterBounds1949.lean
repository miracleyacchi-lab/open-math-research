import OfficialPureNumericRoster1858
import PureNumericRosterCountBound1949
import PureNumericRosterMultiCount1949
namespace RectangularH3.Backwards107
open EarlyTransport46
theorem pure_numeric_roster_le_four_thirds1949 {a b c : ℕ}
    (hs : Strict a b c) (hh : pureNumericRosterHit1858 a b c) : 3*c ≤ 4*L a b := by
  obtain ⟨h⟩ := hh
  let r := expected a b c
  have hbound : 7*r ≤ 4*(a*b) := by
    have hbound' := pure_roster_count_bound1949 h
    change 7*r+2*a≤4*(a*b) at hbound'
    omega
  have hposit : 0 < a+b+c-2 := by have := hs.first; omega
  have hcrit : a*b*c ≤ r*(L a b+c) := by
    have hsum : L a b+c = a+b+c-2 := by have := hs.first; unfold L; omega
    rw [hsum,Nat.mul_comm r]
    exact (ceilDiv_le_iff_le_mul hposit).mp (le_rfl : r ≤ r)
  have hab : 0<a*b := Nat.mul_pos (by have := hs.first; omega)
    (by have := hs.first; have := hs.ordered₁; omega)
  have h : (7*c)*(a*b) ≤ (4*(L a b+c))*(a*b) := by
    calc
      _ = 7*(a*b*c) := by ring
      _ ≤ 7*(r*(L a b+c)) := Nat.mul_le_mul_left 7 hcrit
      _ = (7*r)*(L a b+c) := by ring
      _ ≤ (4*(a*b))*(L a b+c) := Nat.mul_le_mul_right _ hbound
      _ = (4*(L a b+c))*(a*b) := by ring
  have h' := Nat.le_of_mul_le_mul_right h hab
  omega

theorem pure_numeric_roster_not_projective1949 {a b c : ℕ}
    (hs : Strict a b c) (h : L a b+b<c) : ¬ pureNumericRosterHit1858 a b c := by
  intro hh
  have h1 := pure_numeric_roster_le_four_thirds1949 hs hh
  have h2 : L a b ≤ 2*b := by unfold L; have := hs.ordered₁; omega
  omega

theorem pure_numeric_roster_not_upper471949 {a b c : ℕ}
    (hs : Strict a b c) (ha : 25≤a) (h : 2*L a b≤c+5) : ¬ pureNumericRosterHit1858 a b c := by
  intro hh
  have h1 := pure_numeric_roster_le_four_thirds1949 hs hh
  have h2 : 48≤L a b := by unfold L; have := hs.ordered₁; omega
  omega
#print axioms pure_numeric_roster_le_four_thirds1949
#print axioms pure_numeric_roster_not_projective1949
#print axioms pure_numeric_roster_not_upper471949
theorem pure_numeric_roster_multiclass_le_six_fifths1949 {a b c : ℕ}
    (hs : Strict a b c) (h : PureNumericRoster1858 a b c (expected a b c)) (hk : 2≤h.k) : 5*c ≤ 6*L a b := by
  let r := expected a b c
  have hbound : 11*r ≤ 6*(a*b) := by
    have hbound' := pure_roster_multiclass_count_bound1949 h hk
    change 11*r+3*a≤6*(a*b) at hbound'
    omega
  have hposit : 0 < a+b+c-2 := by have := hs.first; omega
  have hcrit : a*b*c ≤ r*(L a b+c) := by
    have hsum : L a b+c = a+b+c-2 := by have := hs.first; unfold L; omega
    rw [hsum,Nat.mul_comm r]
    exact (ceilDiv_le_iff_le_mul hposit).mp (le_rfl : r ≤ r)
  have hab : 0<a*b := Nat.mul_pos (by have := hs.first; omega)
    (by have := hs.first; have := hs.ordered₁; omega)
  have h : (11*c)*(a*b) ≤ (6*(L a b+c))*(a*b) := by
    calc
      _ = 11*(a*b*c) := by ring
      _ ≤ 11*(r*(L a b+c)) := Nat.mul_le_mul_left 11 hcrit
      _ = (11*r)*(L a b+c) := by ring
      _ ≤ (6*(a*b))*(L a b+c) := Nat.mul_le_mul_right _ hbound
      _ = (6*(L a b+c))*(a*b) := by ring
  have h' := Nat.le_of_mul_le_mul_right h hab
  omega

theorem pure_roster_single_class_above_six_fifths1949 {a b c : ℕ}
    (hs : Strict a b c) (h : PureNumericRoster1858 a b c (expected a b c))
    (hc : 6*L a b < 5*c) : h.k = 1 := by
  have hd := (h.d ⟨0,by have := h.ha; omega⟩).isLt
  by_contra hne
  have hk : 2≤h.k := by omega
  have := pure_numeric_roster_multiclass_le_six_fifths1949 hs h hk
  omega

#print axioms pure_numeric_roster_multiclass_le_six_fifths1949
#print axioms pure_roster_single_class_above_six_fifths1949
end RectangularH3.Backwards107
