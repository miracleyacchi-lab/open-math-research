import DoubleSelector31
import CompressedCeiling31

/-! On the long side of the official ceiling there is no loss from
the elementary dimension conditions on sheared charts. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear

theorem long_limits {a b c r q : ℕ} (ha : 4≤a) (hab : a≤b) (hc : L a b<c)
    (hr : r=expected a b c) (hm : c*q≤3*r) :
    q≤b ∧ 2*q<3*a ∧ 3≤2*a-q := by
  let D := L a b+c
  have hd : 0<D := by unfold D;omega
  have hceil : r*D<a*b*c+D := by rw [hr];exact expected_upper31 (by omega)
  have hL := show L a b=a+b-2 by rfl
  have hB : q≤b := by
    by_contra e
    have hx : c*(b+1)≤3*r := (Nat.mul_le_mul_left c (by omega)).trans hm
    have hv : 3*(a*b*c)≤c*b*D := by
      calc
        _ = c*b*(3*a) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by unfold D;omega)
    have hy : 3*D≤c*D := Nat.mul_le_mul_right D (by omega)
    have hz := Nat.mul_le_mul_right D hx
    rw [Nat.mul_add c b,Nat.mul_one,Nat.add_mul,Nat.mul_assoc 3 r] at hz
    omega
  have hA : 2*r<a*c := by
    have hx : 2*D ≤ a*c := by
      have m := Nat.mul_le_mul_right c ha
      unfold D
      omega
    have hy : 2*(a*b*c)+a*c≤a*c*D := by
      calc
        _ = a*c*(2*b+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by unfold D;omega)
    have he := Nat.mul_lt_mul_of_pos_left hceil (show 0<2 by omega)
    rw [←Nat.mul_assoc 2 r,Nat.mul_add 2 (a*b*c) D] at he
    exact Nat.lt_of_mul_lt_mul_right (show 2*r*D<a*c*D by omega)
  have hQ : 2*q<3*a := by
    suffices h : c*(2*q)<c*(3*a) from Nat.lt_of_mul_lt_mul_left h
    rw [Nat.mul_left_comm c 2,Nat.mul_left_comm c 3,Nat.mul_comm c a]
    omega
  exact ⟨hB,hQ,by omega⟩

#print axioms long_limits
end RectangularH3.ShortPencil.Steiner.Directed.Shear
