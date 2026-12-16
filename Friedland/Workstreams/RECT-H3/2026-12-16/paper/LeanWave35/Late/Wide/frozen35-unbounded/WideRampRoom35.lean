import WideBackFinal30

/-! The upper ceiling bound controls the width needed by the
diagonal extension. This does not constrain the size of a, b or p. -/
namespace RectangularH3.Wide29
open Packet.Multi.Spare
variable {a b c q p : ℕ}

theorem ramp_room (H : Strict a b c) (ha : 6≤a) (hq : 0<q) (hu : q≤4)
    (he : q*expected a b c=p*c) : 3*p≤q*b+3 := by
  have hab := H.ordered₁
  have hbc := H.ordered₂
  let D := a+b+c-2
  let L := a+2*b-1
  have hd : L≤D := by unfold L D;omega
  have hc : D≤3*c := by unfold D;omega
  have h₀ : p*D<q*(a*b)+3*q := by
    apply Nat.lt_of_mul_lt_mul_right (a:=c)
    calc
      _ = q*(D*expected a b c) := by
        rw [show p*D*c=D*(p*c) by ring,←he];ring
      _ < q*(a*b*c+D) := Nat.mul_lt_mul_of_pos_left (ceiling_bounds H).2.2.2 hq
      _ ≤ q*(a*b*c+3*c) := Nat.mul_le_mul_left q (Nat.add_le_add_left hc _)
      _ = _ := by ring
  by_contra! h
  have h₁ := Nat.mul_le_mul (show q*b+4≤3*p by omega) hd
  rw [Nat.mul_assoc 3 p D] at h₁
  have h₂ : (q*b+4)*L+(q*b+4) = q*(a*b)+2*(q*(b*b))+4*a+8*b := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,show L+1=a+2*b by unfold L;omega]
    ring
  have h₃ := Nat.mul_le_mul_left q (Nat.mul_le_mul_right b hab)
  have h₄ := Nat.mul_le_mul_right b hu
  omega

#print axioms ramp_room
end RectangularH3.Wide29
