import WideArm34

/-! Marked C-ribbons carry the exact inherited C-arm count. The budget
is additive because every outside mark is paid as a C-arm. -/
namespace RectangularH3.Wide29
open Split26
variable {a q p w r y w' r' y' : ℕ}

structure Ribbon (a q p w r y : ℕ) : Prop where
  marks : r≤p
  cost : q*y+(a-2+q)*r=(q*a-p)*w
  chart : NatRealized a q w r 0 y (p-r)

theorem Ribbon.add (h : Ribbon a q p w r y) (g : Ribbon a q p w' r' y')
    (hr : r+r'≤p) : Ribbon a q p (w+w') (r+r') (y+y') := by
  refine ⟨hr,?_,?_⟩
  · calc
      _ = (q*y+(a-2+q)*r) + (q*y'+(a-2+q)*r') := by ring
      _ = _ := by rw [h.cost,g.cost,Nat.mul_add]
  · apply realized_nat_split a q w w' r r' 0 0 y y' (p-(r+r'))
    · rw [show p-(r+r')+r'=p-r by omega];exact h.chart
    · rw [show p-(r+r')+r=p-r' by omega];exact g.chart

theorem Ribbon.times (h : Ribbon a q p w r y) (n : ℕ) (hr : n*r≤p) :
    Ribbon a q p (n*w) (n*r) (n*y) := by
  induction n with
  | zero =>
    simp only [Nat.zero_mul]
    exact ⟨Nat.zero_le _,by simp,emptyC ..⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hr
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    exact (ih (by omega)).add h hr

theorem Ribbon.finish (h : Ribbon a q p w p y) :
    (q*a-p)*w=p*(a-2)+q*(p+y) ∧ NatRealized a q w p 0 y 0 := by
  refine ⟨?_,?_⟩
  · rw [←h.cost];ring
  · simpa only [Nat.sub_self] using h.chart

#print axioms Ribbon.add
#print axioms Ribbon.times
#print axioms Ribbon.finish
end RectangularH3.Wide29
