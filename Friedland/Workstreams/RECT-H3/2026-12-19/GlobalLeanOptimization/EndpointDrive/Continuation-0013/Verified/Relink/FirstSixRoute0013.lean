import Plateau
namespace RectangularH3
open scoped Nat

/-- Axes 4--6 introduce no independent firstAxes obligation once the two
overlapping early and smallDeficit leaves have been discharged. -/
theorem first_six_routes0013 {a b c : Nat} (hs : Strict a b c)
    (ha : a ≤ 6) : c ≤ L a b + 4 ∨ deficit a b c ≤ 3*b := by
  by_cases he : c ≤ L a b + 4
  · exact Or.inl he
  right
  have hpos : 0<c := by have := hs.ordered₂; omega
  have hd : 0<a+b+c-2 := by have := hs.first; omega
  have hD : a+b+c-2≤2*c := by unfold L at he; omega
  have hceil : a*b*c≤(a+b+c-2)*expected a b c := by
    apply (_root_.ceilDiv_le_iff_le_mul hd).1
    exact le_rfl
  have hmul : a*b*c≤(2*expected a b c)*c := by
    calc
      _ ≤ (a+b+c-2)*expected a b c := hceil
      _ ≤ (2*c)*expected a b c := Nat.mul_le_mul_right _ hD
      _ = _ := by ring
  have hab : a*b≤2*expected a b c := Nat.le_of_mul_le_mul_right hmul hpos
  have h6 : a*b≤6*b := Nat.mul_le_mul_right b ha
  unfold deficit
  omega
#print axioms first_six_routes0013
end RectangularH3
