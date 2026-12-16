import AxisSplitWidth

/-! The remainder-two gate is applicable already when the first axis
is at least half the group size plus two; no upper bound on widths. -/
namespace RectangularH3.AxisGraph.Split
variable {a b c d h q : ℕ}

theorem two_room_half (hs : Strict a b c) (hE : deficit a b c=L a b+d)
    (hd : d=2*h) (hL : L a b=d*q+2) (hq : 3≤q) (hh : 2≤h)
    (ha : h+4≤2*a) : h*(q+1)+d.choose 2≤expected a b c := by
  by_cases hp : h+3≤a
  · exact two_room hs hE hd hL hq hp
  have hR : a*b=expected a b c+(L a b+d) := by unfold deficit at hE; omega
  have hq' : 3*h≤h*q := by rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_left h hq
  have hmul : d*q=2*(h*q) := by rw [hd,Nat.mul_assoc]
  have hL' : L a b + d = 2*(h*(q+1))+2 := by rw [hL,hd]; ring
  have hfirst := hs.first
  have hb : 5*h+2≤b := by unfold L at hL; omega
  have hbig : 5*(h*h)+7*h+2≤(2*a-3)*b := by
    calc
      _ = (h+1)*(5*h+2) := by ring
      _ ≤ (2*a-3)*b := Nat.mul_le_mul (by omega) hb
  have htwice : 2*(a*b) = (2*a-3)*b+3*b := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 3≤2*a),Nat.mul_assoc]
  have hchoose : 2*d.choose 2 ≤ 4*(h*h) := by
    have hu : d*(d-1) ≤ 4*(h*h) := by
      calc
        _ ≤ d*d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = (2*h)*(2*h) := by rw [hd]
        _ = _ := by ring
    rw [Nat.choose_two_right, Nat.mul_comm 2]
    exact (Nat.div_mul_le_self _ _).trans hu
  have hsq : 2*h≤h*h := Nat.mul_le_mul_right h hh
  unfold L at hR hL'
  omega

theorem strict_two_half (hs : Strict a b c) (hE : deficit a b c=L a b+d)
    (hh : 2≤h) (hd : d=2*h) (hL : L a b=d*q+2) (hq : 3≤q) (ha : h+4≤2*a) :
    GridSpan a b c (expected a b c) :=
  strict_one hs hE (by omega) hq (le_refl 2) (by omega) (by rw [hd,Nat.mul_comm] : d=h*2)
    hL (two_room_half hs hE hd hL hq hh ha)

#print axioms two_room_half
#print axioms strict_two_half
end RectangularH3.AxisGraph.Split
