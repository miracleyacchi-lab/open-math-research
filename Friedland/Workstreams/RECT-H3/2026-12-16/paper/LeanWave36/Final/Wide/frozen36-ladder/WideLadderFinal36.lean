import WideLadderBudget36
import WideScaledRise36

/-! End-to-end integer grid at arbitrary consecutive scale l,l+1.
All core capacities and the coin threshold follow in the proof;
no hidden primitivity assumption is used. -/
namespace RectangularH3.Wide29.Ladder
open Split26 Packet.Multi.Spare
variable {a b c l r x k : ℕ}

theorem bounds (hl : 2≤l) (hr : 1≤r) (hx : 1≤x)
    (hc : (l-1)*x≤(l+1)*r+1) :
    2≤Q r x ∧ Q r x≤A l r ∧ Q r x≤P l r x ∧
      Q r x+P l r x≤Q r x*A l r := by
  have hr₀ := Nat.le_mul_of_pos_left r (show 0<l+1 by omega)
  have hx₀ := Nat.le_mul_of_pos_left x (show 0<l-1 by omega)
  have h₁ := Nat.mul_le_mul_right ((l+1)*r) hl
  rw [←Nat.mul_assoc l (l+1) r] at h₁
  have hq : 2≤Q r x := by unfold Q;omega
  have hp : Q r x≤P l r x := by
    have h₂ := Nat.le_mul_of_pos_left r (show 0<l by omega)
    have h₃ := Nat.le_mul_of_pos_left (l*r) hx
    unfold P Q
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h₄ := Nat.mul_le_mul_left (Q r x) (height hl r)
  have h₅ : P l r x≤Q r x*(l*r+1) := by
    unfold P Q
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_left_comm (Q r x) 2] at h₄
  exact ⟨hq,by unfold Q A;omega,hp,by omega⟩

theorem joined (H : Strict a b c) (hl : 2≤l) (hr : 1≤r) (hx : 1≤x)
    (hc : (l-1)*x≤(l+1)*r+1)
    (ha : a=A l r+Q r x*k) (hb : W l x≤b)
    (hd : Q r x∣c) (h : Q r x*expected a b c=P l r x*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hq,hqa,hp,hD⟩ := bounds hl hr hx hc
  obtain ⟨n,hn⟩ := hd
  have hA : A l r≤a := by omega
  have hB := H.ordered₁
  have ha' : A l r+Q r x*k≤b := by omega
  have hN := copies H hl hx hA hb hn h
  have hN' := (Nat.mul_le_mul_left l (show l-1≤l+1 by omega)).trans hN
  obtain ⟨i,j,hij⟩ := coin (by omega : 0<l) hN'
  obtain ⟨U,hU,G⟩ := (lower hl hr hx).rise (by omega) hq hqa hp hD hb ha'
  obtain ⟨V,hV,F⟩ := (upper hl hr hx hc).rise (by omega) hq hqa hp hD hb ha'
  rw [←ha] at G F
  exact scaled_critical H (by omega) (by omega) hU hV G F hn hij h

theorem coprime_joined (H : Strict a b c) (hl : 2≤l) (hr : 1≤r) (hx : 1≤x)
    (hc : (l-1)*x≤(l+1)*r+1)
    (ha : a=A l r+Q r x*k) (hb : W l x≤b)
    (hd : Nat.Coprime (Q r x) (P l r x)) (h : Q r x*expected a b c=P l r x*c) :
    GridSpan a b c (expected a b c) :=
  joined H hl hr hx hc ha hb (hd.dvd_of_dvd_mul_left ⟨_,h.symm⟩) h

#print axioms bounds
#print axioms joined
#print axioms coprime_joined
end RectangularH3.Wide29.Ladder
