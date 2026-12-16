import PacketShiftTest

/-!
# Widthwise lower atlas for the first unresolved axis

This checker never reads a matrix. A mask bit explicitly marks each
omitted key; a zero bit requires divisibility or a checked shifted plan.
Since L=11+b, offset j denotes c=b+16+j and the width has b+1 keys.
-/
namespace RectangularH3.Packet.Thirteen

def valid (b mask : Nat) (data : List Nat) (j : Nat) : Bool :=
  let c := b+16+j
  let div := Atlas.rank 13 b c % 13 == 0
  if mask.testBit j then !div
  else div || Shift.check 13 b c ((data[j]?).getD 0)

def certified (b mask : Nat) (data : List Nat) : Prop :=
  Atlas.every (valid b mask data) (b+1) = true

theorem apply_plan {b c mask : Nat} {data : List Nat}
    (hl : b+16≤c) (hu : c≤2*b+16)
    (h : certified b mask data) (hm : mask.testBit (c-(b+16)) = false) :
    13 ∣ Atlas.rank 13 b c ∨ ∃ code, Shift.check 13 b c code = true := by
  have hx := Atlas.every_ok h (c-(b+16)) (by omega)
  simp only [valid,hm,Bool.false_eq_true,if_false,Nat.add_sub_of_le hl,
    Bool.or_eq_true,beq_iff_eq] at hx
  rcases hx with hdiv | hplan
  · exact .inl (Nat.dvd_of_mod_eq_zero hdiv)
  exact .inr ⟨_,hplan⟩

end RectangularH3.Packet.Thirteen
