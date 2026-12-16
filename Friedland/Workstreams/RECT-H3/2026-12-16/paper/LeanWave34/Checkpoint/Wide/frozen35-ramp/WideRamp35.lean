import WideHalf35

/-! Two-dimensional exact growth. Increasing only the first dimension
fixes the numerator. This construction instead takes p to p+q², a to
a+2q and w to w+3q, and recycles the same two actual side charts. -/
namespace RectangularH3.Wide29
open Split26
variable {q a p w y u v : ℕ}

structure Ramp (q a p w y u v : ℕ) : Prop where
  cost : q*a*w+2*p=p*(a+q+w)+q*y
  sideCost : u+3*p=2*q*a
  capCost : v+2*p=q*w+2*q
  main : NatRealized a q w p 0 y 0
  side : NatRealized a q (3*q) 0 (q*q) u p
  cap : NatRealized (2*q) q (w+3*q) (q*q) p v 0

def Elbow (q : ℕ) := NatRealized (2*q) q (3*q) 0 (q*q) (q*q) (q*q)

theorem Ramp.step (e : Elbow q) (h : Ramp q a p w y u v) :
    Ramp q (a+2*q) (p+q*q) (w+3*q) (y+u+v) (u+q*q) (v+q*q) := by
  constructor
  · calc
      _ = (q*a*w+2*p) + q*(2*q*a+(q*w+2*q)) + q*q*(a+w+6*q) := by ring
      _ = (p*(a+q+w)+q*y) + q*((u+3*p)+(v+2*p)) + q*q*(a+w+6*q) := by
        rw [h.cost,h.sideCost,h.capCost]
      _ = _ := by ring
  · calc
      _ = (u+3*p) + 4*(q*q) := by ring
      _ = _ := by rw [h.sideCost];ring
  · calc
      _ = (v+2*p) + 3*(q*q) := by ring
      _ = _ := by rw [h.capCost];ring
  · have H := realized_nat_split a q w (3*q) p 0 0 (q*q) y u 0 h.main
      (by rw [Nat.zero_add];exact h.side)
    apply Pencil35.split_first (x:=0) (s:=q*q) (r:=p) (y:=y+u) (u:=v) (z:=0) (v:=0)
    · exact H
    · rw [Nat.zero_add];exact h.cap
  · exact Pencil35.split_first (x:=q*q) (s:=0) (r:=0) h.side e
  · exact realized_nat_split (2*q) q (w+3*q) (3*q) (q*q) 0 p (q*q) v (q*q) 0
      h.cap (by rw [Nat.zero_add];exact e)

/-- The width, anchor height and numerator are all unbounded along
this exact progression. The outside owners are counted at each join. -/
theorem Ramp.grow (e : Elbow q) (h : Ramp q a p w y u v) (k : ℕ) :
    ∃ Y U V : ℕ, Ramp q (a+2*q*k) (p+q*q*k) (w+3*q*k) Y U V := by
  induction k with
  | zero => exact ⟨y,u,v,h⟩
  | succ k ih =>
    obtain ⟨Y,U,V,H⟩ := ih
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc,
      ←Nat.add_assoc]
    exact ⟨_,_,_,H.step e⟩

theorem Ramp.budget (h : Ramp q a p w y u v) (ha : 2≤a) (hp : p≤q*a) :
    (q*a-p)*w=p*(a-2)+q*(p+y) := by
  have he : q*a*w=(q*a-p)*w+p*w := by rw [← Nat.add_mul,Nat.sub_add_cancel hp]
  have hf : p*(a+q+w) = p*(a-2)+p*2+p*q+p*w := by
    rw [←Nat.mul_add,show a-2+2=a by omega];ring
  have H := h.cost
  rw [he,hf,Nat.mul_comm p 2,Nat.mul_comm p q] at H
  rw [Nat.mul_add]
  omega

#print axioms Ramp.step
#print axioms Ramp.grow
#print axioms Ramp.budget
end RectangularH3.Wide29
