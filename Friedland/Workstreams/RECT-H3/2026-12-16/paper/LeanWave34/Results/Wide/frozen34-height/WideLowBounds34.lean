import WideBackFinal30

/-! A ceiling bound exposes space for small-numerator height anchors. -/
namespace RectangularH3.Wide29
open Packet.Multi.Spare
variable {a b c p : ℕ}

theorem anchor_width (H : Strict a b c) (ha : 13≤a)
    (he : 4*expected a b c=p*c) :
    5≤p ∧ p<2*a ∧ p+8≤2*b := by
  have hab := H.ordered₁
  have hbc := H.ordered₂
  obtain ⟨hl,hu⟩ := first_ratio_bounds H
  have hx := Nat.mul_lt_mul_of_pos_left hl (show 0<4 by decide)
  rw [he] at hx
  have hp := Nat.lt_of_mul_lt_mul_right hx
  have hy := Nat.mul_lt_mul_of_pos_left hu (show 0<2 by decide)
  rw [←Nat.mul_assoc,show 2*2=4 by decide,he,←Nat.mul_assoc] at hy
  have hu' := Nat.lt_of_mul_lt_mul_right hy
  refine ⟨hp,hu',?_⟩
  let D := a+b+c-2
  let L := a+2*b-1
  have hd : L≤D := by unfold L D;omega
  have hc : D≤3*c := by unfold D;omega
  have h₀ : p*D<4*(a*b)+12 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=c)
    calc
      _ = 4*(D*expected a b c) := by
        rw [show p*D*c=D*(p*c) by ring,←he];ring
      _ < 4*(a*b*c+D) := Nat.mul_lt_mul_of_pos_left (ceiling_bounds H).2.2.2
        (by decide)
      _ ≤ 4*(a*b*c+3*c) := Nat.mul_le_mul_left 4 (Nat.add_le_add_left hc _)
      _ = _ := by ring
  by_contra! h
  have h₁ : 2*b*L≤p*D+7*L :=
    (Nat.mul_le_mul_right L (show 2*b≤p+7 by omega)).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left p hd) _)
  have h₂ : 2*b*L+2*b=2*(a*b)+4*(b*b) := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,show L+1=a+2*b by unfold L;omega]
    ring
  have h₃ := Nat.mul_le_mul_right b hab
  have h₄ := Nat.mul_le_mul_right b (show 26≤2*b by omega)
  rw [Nat.mul_assoc] at h₄
  have h₅ : L≤3*b := by unfold L;omega
  omega

theorem odd_anchor_width (H : Strict a b c) (ha : 13≤a) (ho : p%2≠0)
    (he : 4*expected a b c=p*c) :
    5≤p ∧ p<2*a ∧ p+9≤2*b := by
  obtain ⟨h₁,h₂,h₃⟩ := anchor_width H ha he
  exact ⟨h₁,h₂,by omega⟩

#print axioms anchor_width
#print axioms odd_anchor_width
end RectangularH3.Wide29
