import WideLadder36

/-! The original critical volume forces enough copies for the
consecutive scales. There is no additional Frobenius or rounding
hypothesis in the ladder theorem. -/
namespace RectangularH3.Wide29.Ladder
open Packet.Multi.Spare
variable {a b c l r x n : ℕ}

theorem height (hl : 2≤l) (r : ℕ) : 2*(l*r+1)≤A l r := by
  have h := Nat.mul_le_mul_right r
    (Nat.mul_le_mul_left l (show 2≤l+1 by omega))
  rw [show l*2*r=2*(l*r) by ring] at h
  unfold A;omega

theorem base_gate (H : Strict a b c) (hl : 2≤l) (ha : A l r≤a)
    (h : Q r x*expected a b c=P l r x*c) :
    Q r x*(A l r*b)≤(A l r+b+c-2)*P l r x := by
  have hc := Nat.zero_lt_of_lt H.ordered₂
  have h₀ : Q r x*(a*b)≤(a+b+c-2)*P l r x := by
    apply Nat.le_of_mul_le_mul_right _ hc
    calc
      _ = Q r x*(a*b*c) := by ring
      _ ≤ Q r x*((a+b+c-2)*expected a b c) :=
        Nat.mul_le_mul_left _ (ceiling_bounds H).2.2.1
      _ = _ := by rw [Nat.mul_left_comm,h];ring
  have h₁ := H.ordered₁
  have h₂ := height hl r
  have hp : P l r x≤Q r x*b := by
    unfold P Q
    exact Nat.mul_le_mul (by omega) (by omega)
  let d := a-A l r
  have hd : a=A l r+d := (Nat.add_sub_of_le ha).symm
  have h₃ := Nat.mul_le_mul_right d hp
  have h₄ : a+b+c-2=A l r+b+c-2+d := by omega
  rw [h₄,show Q r x*(a*b)=Q r x*(A l r*b)+(Q r x*b)*d by rw [hd];ring,
    Nat.add_mul _ d (P l r x),Nat.mul_comm d (P l r x)] at h₀
  omega

theorem copies (H : Strict a b c) (hl : 2≤l) (hx : 1≤x)
    (ha : A l r≤a) (hb : W l x≤b) (hn : c=Q r x*n)
    (h : Q r x*expected a b c=P l r x*c) :
    l*(l+1)≤n := by
  have h₀ := base_gate H hl ha h
  have h₁ := height hl r
  by_contra! hh
  have hq : 0<Q r x := by unfold Q;omega
  have hc : c<Q r x*(l*(l+1)) := by
    rw [hn];exact Nat.mul_lt_mul_of_pos_left hh hq
  have h₂ : x*(A l r+b+c-2)<2*Q r x*b := by
    calc
      _ = x*(l*(l+1)*r+b+c) := by
        rw [show A l r+b+c-2=l*(l+1)*r+b+c by unfold A;omega]
      _ < x*(l*(l+1)*r+b+Q r x*(l*(l+1))) :=
        Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hc _) hx
      _ = x*b+W l x*(2*r+x) := by unfold W Q;ring
      _ ≤ x*b+b*(2*r+x) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _
      _ = _ := by unfold Q;ring
  have h₃ : (A l r+b+c-2)*P l r x<Q r x*(A l r*b) := by
    calc
      _ = x*(A l r+b+c-2)*(l*r+1) := by unfold P;ring
      _ < 2*Q r x*b*(l*r+1) := Nat.mul_lt_mul_of_pos_right h₂ (by omega)
      _ = Q r x*(2*(l*r+1)*b) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₁)
  exact (not_lt_of_ge h₀) h₃

#print axioms height
#print axioms base_gate
#print axioms copies
end RectangularH3.Wide29.Ladder
