import ShearAtomic34
import Lean.Elab.Tactic.Grind

/-! Every fixed palette of independent widths misses members of this
family in all three orientations.  On the first and second orientations,
even an arbitrarily large collection of strictly smaller blocks fails.
On the third, at least one width is at least L=a+b−2. -/
namespace RectangularH3.PencilBudget31

theorem no_proper_axes {s a b c r : Nat} (t : Nat)
    (hs : s=t+2) (ha : a=s+2) (hb : b=s*s*a) (hc : c=s*b)
    (hr : r=s*a*(t*t+5*t+5)+1) :
    4≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧ a+b-2<c ∧
    r*(a+b+c-2)=a*b*c+s ∧ s<a+b+c-2 ∧
    (∀ P, Quotas (b*c) (b+c-2) a r P → ∃ x ∈ P, a≤x.1) ∧
    (∀ P, Quotas (a*c) (a+c-2) b r P → ∃ x ∈ P, b≤x.1) ∧
    (∀ P, Quotas (a*b) (a+b-2) c r P → ∃ x ∈ P, a+b-2≤x.1) := by
  have s0 : 2≤s := by omega
  have b0 : 4*a≤b := by rw [hb];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul s0 s0)
  have c0 : 2*b≤c := by rw [hc];exact Nat.mul_le_mul_right _ s0
  have upper : (a-1)*(b-1)+(s+1)=c+b := by
    rw [show a-1=s+1 by omega,←Nat.mul_succ,show (b-1).succ=b by omega,hc,Nat.add_mul,Nat.one_mul]
  have slack : r*(a+b+c-2)=a*b*c+s := by
    rw [show a+b+c-2=s+b+c by omega,hr,hc,hb,ha,hs]
    grind
  refine ⟨by omega,by omega,by omega,by omega,by omega,slack,by omega,?_,?_,?_⟩
  · intro P H
    have sm : (a-1)*s<b+c-2 := by
      have z := Nat.mul_le_mul_left s (show a-1≤a by omega)
      have y := Nat.mul_le_mul_right (s*a) (show 1≤s by omega)
      rw [Nat.one_mul,←Nat.mul_assoc,hb.symm] at y
      rw [Nat.mul_comm s (a-1)] at z
      omega
    apply atomic_quota (n:=a) (r:=r) (u:=1) (w:=s*(t*t+5*t+5)) (by omega) _ sm _ H
    · rw [Nat.mul_comm a r,←Nat.mul_add,show b+c-2+a=a+b+c-2 by omega,slack]
      rw [Nat.mul_assoc]
    rw [Nat.mul_one,hr,Nat.mul_comm s a,Nat.mul_assoc]
  · intro P H
    have sm : (b-1)*s<a+c-2 := by
      have h := Nat.mul_le_mul_right s (show b-1≤b by omega)
      rw [Nat.mul_comm b s,←hc] at h
      omega
    apply atomic_quota (n:=b) (r:=r) (u:=1+s*a)
      (w:=s+1+a*(t*t+5*t+5)) (by omega) _ sm _ H
    · rw [Nat.mul_comm b r,←Nat.mul_add,show a+c-2+b=a+b+c-2 by omega,slack]
      rw [Nat.mul_assoc,Nat.mul_left_comm]
    rw [hr,hb,ha,hs]
    grind
  intro P H
  let k := (s+1)*(s+1)
  let v := s*s+s+1
  have sep : c*k=v*r+(t+1) := by unfold k v;rw [hr,hc,hb,ha,hs];grind
  have unit : k*(a+b-2)+v*r=v*(a*b)+1 := by
    unfold k v
    rw [show a+b-2=s+b by omega,hr,hb,ha,hs]
    grind
  obtain ⟨x,hx,h⟩ := quota_width (k:=k) (v:=v) H (by omega)
  rw [unit,Nat.add_sub_cancel_left,Nat.mul_one] at h
  exact ⟨x,hx,h⟩

#print axioms no_proper_axes
end RectangularH3.PencilBudget31
