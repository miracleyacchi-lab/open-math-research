import ShearAxes34
import ShearMaximum34

namespace RectangularH3.PencilBudget31

/-- Arithmetic property, deliberately weaker than geometric realizability. -/
def Available (N L n r W : Nat) :=
  ∃ P, Quotas N L n r P ∧ ∀ x ∈ P, 0<x.1 ∧ x.1≤W

theorem available_iff {N L n r m W : Nat}
    (lo : ∀ P, Quotas N L n r P → ∃ x ∈ P, m≤x.1)
    (hi : Available N L n r m) : Available N L n r W ↔ m≤W := by
  constructor
  · rintro ⟨P,H,B⟩
    obtain ⟨x,hx,h⟩ := lo P H
    exact Nat.le_trans h (B x hx).2
  intro e
  obtain ⟨P,H,B⟩ := hi
  exact ⟨P,H,fun x hx => ⟨(B x hx).1,Nat.le_trans (B x hx).2 e⟩⟩

theorem unsplit {N L n r : Nat} (hn : 0<n) (h : N*n≤r*(n+L)) :
    Available N L n r n := by
  apply quota_of_slope (q:=r) hn _ (Nat.le_refl _)
  rw [Nat.mul_comm n N,Nat.mul_comm n r,←Nat.mul_add]
  exact h

theorem sharp_widths {s a b c r : Nat} (t : Nat)
    (hs : s=t+2) (ha : a=s+2) (hb : b=s*s*a) (hc : c=s*b)
    (hr : r=s*a*(t*t+5*t+5)+1) (W : Nat) :
    (Available (b*c) (b+c-2) a r W ↔ a≤W) ∧
    (Available (a*c) (a+c-2) b r W ↔ b≤W) ∧
    (Available (a*b) (a+b-2) c r W ↔ a+b-2≤W) := by
  obtain ⟨hA,hB,hC,_,_,X,_,A,B,C⟩ := no_proper_axes t hs ha hb hc hr
  refine ⟨available_iff A (unsplit (by omega) ?_),available_iff B (unsplit (by omega) ?_),
    available_iff C (quota_max_L (by omega) ?_)⟩
  · rw [show a+(b+c-2)=a+b+c-2 by omega,X,show b*c*a=a*b*c by ac_rfl]
    omega
  · rw [show b+(a+c-2)=a+b+c-2 by omega,X,show a*c*b=a*b*c by ac_rfl]
    omega
  rw [show c+(a+b-2)=a+b+c-2 by omega,X]
  omega

#print axioms available_iff
#print axioms sharp_widths
end RectangularH3.PencilBudget31
