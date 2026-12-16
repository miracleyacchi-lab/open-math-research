import WideStrided36
import WideLadderFinal36

/-! Larger strides permit arbitrary ribbon aspect ratios. In this
range the coarse bound 3R≥ab already pays for both scales. -/
namespace RectangularH3.Wide29.Ladder
open Split26 Packet.Multi.Spare
variable {a b c l j r x t n k : ℕ}

theorem many_copies (H : Strict a b c) (hx : 1≤x) (ha : 3*(l*r+1)≤a)
    (hb : W t x≤b) (hn : c=Q r x*n)
    (h : Q r x*expected a b c=P l r x*c) : t*(t+1)≤n := by
  have hq : 0<Q r x := by unfold Q;omega
  have h₀ : expected a b c=P l r x*n :=
    Nat.eq_of_mul_eq_mul_left hq (by rw [h,Nat.mul_left_comm,←hn])
  have h₁ := H.ordered₁
  have h₂ := H.ordered₂
  have h₃ := H.first
  have h₄ : a*b≤3*expected a b c := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<c by omega)
    calc
      _ ≤ (a+b+c-2)*expected a b c := (ceiling_bounds H).2.2.1
      _ ≤ 3*c*expected a b c := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ hx
  apply Nat.le_of_mul_le_mul_left _ (show 0<a by omega)
  calc
    _ ≤ a*b := Nat.mul_le_mul_left a hb
    _ ≤ 3*expected a b c := h₄
    _ = 3*(l*r+1)*(n*x) := by rw [h₀];unfold P;ring
    _ ≤ _ := Nat.mul_le_mul_right _ ha

theorem strided_joined (H : Strict a b c) (hl : 2≤l) (hj : 2≤j) (hr : 1≤r)
    (hx : 1≤x) (ht : t=l*j) (hc : (l-1)*x≤(t+1)*r+j+1)
    (ha : a=A t r+Q r x*k) (hb : W t x≤b)
    (hd : Q r x∣c) (h : Q r x*expected a b c=P l r x*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨n,hn⟩ := hd
  have h₀ := Nat.mul_le_mul hl hj
  have h₁ := Nat.le_mul_of_pos_right l (show 0<j by omega)
  have h₂ := Nat.le_mul_of_pos_left j (show 0<l by omega)
  have h₃ := Nat.le_mul_of_pos_left x (show 0<l-1 by omega)
  have h₄ := Nat.le_mul_of_pos_left r (show 0<t+1 by omega)
  have h₅ := Nat.le_mul_of_pos_right (t+1) hr
  have h₆ := Nat.mul_le_mul_right ((t+1)*r) (show 4≤t by omega)
  rw [←Nat.mul_assoc t] at h₆
  have h₇ := Nat.mul_le_mul_right r (show l≤t+1 by omega)
  have hq : 2≤Q r x := by unfold Q;omega
  have hqa : Q r x≤A t r := by unfold Q A;omega
  have h₈ : 3*(l*r+1)≤A t r := by unfold A;omega
  have hp : Q r x≤P l r x := by
    have h₉ := Nat.le_mul_of_pos_left r (show 0<l by omega)
    have h₁₀ := Nat.le_mul_of_pos_left (l*r) hx
    unfold P Q
    rw [Nat.mul_add,Nat.mul_one];omega
  have hD : Q r x+P l r x≤Q r x*A t r := by
    have h₉ := Nat.mul_le_mul_left (Q r x) (show 1+(l*r+1)≤A t r by omega)
    have h₁₀ : P l r x≤Q r x*(l*r+1) := by
      unfold P Q;exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_add,Nat.mul_one] at h₉;omega
  have ha' : A t r+Q r x*k≤b := ha.symm.le.trans H.ordered₁
  have hN := many_copies H hx (h₈.trans (by omega)) hb hn h
  have hN' := (Nat.mul_le_mul_left t (show t-1≤t+1 by omega)).trans hN
  obtain ⟨i,i',hij⟩ := coin (by omega : 0<t) hN'
  obtain ⟨U,hU,G⟩ := (strided_low hl hj hr hx ht).rise (by omega) hq hqa hp hD hb ha'
  obtain ⟨V,hV,F⟩ := (strided_high hl hj hr hx ht hc).rise (by omega) hq hqa hp hD hb ha'
  rw [←ha] at G F
  exact scaled_critical H (by omega) (by omega) hU hV G F hn hij h

#print axioms many_copies
#print axioms strided_joined
end RectangularH3.Wide29.Ladder
