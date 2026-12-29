import Rim994

namespace Rim994
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65000
variable {a b d e s : Nat}

/-- Upper bound for the second dimension at any given excess. -/
def roof (d:Nat) : Nat :=
  let t:=(d+1)/2
  max 25000 (t*(t-2+d)*d)

theorem middle (hd:32≤d) (ad:2*a=d+2)
    (up:2*e≤a*(a-2+d)*d) :
    e < ((d+1)/2)*((d+1)/2-2+d)*d := by
  let t:=(d+1)/2
  let x:=t-2+d
  have dx:2*t<x:=by unfold x t;omega
  have ta:a=t+1:=by unfold t;omega
  have eq:a-2+d=x+1:=by unfold x;omega
  have tx:3*x≤t*x:=Nat.mul_le_mul_right x (by omega)
  have room:a*(a-2+d)<t*x+t*x:=by
    rw[eq,ta,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega
  have z:=Nat.mul_lt_mul_of_pos_right room (show 0<d by omega)
  rw[Nat.add_mul] at z
  change e<t*x*d
  omega

theorem limits (wide:4*a≤b) (hd:32≤d) (hb:25000≤b)
    (he:e+2=a+b+d) (lt:e<a*(a-2+d)*d)
    (use : 10*d≤b → d*d≤e →
      2*a≤d+2 ∧ (d+7≤3*a → 2*s+2≤d) ∧ a-2≤s ∧
      Nat.gcd d e=1 ∧ s=e%d ∧ (2*a=d+2 → 2*e≤a*(a-2+d)*d)) :
    34≤d ∧ b<roof d := by
  let t:=(d+1)/2
  have ht:d≤t*(t-2+d):=by
    have q:=Nat.mul_le_mul (show 1≤t by unfold t;omega) (show d≤t-2+d by unfold t;omega)
    omega
  have lo:=Nat.mul_le_mul_right d ht
  have lb:=Nat.mul_le_mul_right d (show 32≤d by omega)
  have below:e<t*(t-2+d)*d:=by
    apply Classical.byContradiction
    intro z
    obtain ⟨cap,_,_,_,_,up⟩:=use (by omega) (by omega)
    by_cases w:2*a=d+2
    · exact z (middle hd w (up w))
    have at':a≤t:=by unfold t;omega
    have q:=Nat.mul_le_mul_right d (Nat.mul_le_mul at' (show a-2+d≤t-2+d by omega))
    omega
  refine ⟨?_,by change b<max 25000 (t*(t-2+d)*d);omega⟩
  apply Classical.byContradiction
  intro n
  have tt:t≤16 ∨ d=33:=by unfold t;omega
  have impossible (l:a≤16):False:=by
    have u:=Nat.mul_le_mul (Nat.mul_le_mul l (show a-2+d≤47 by omega)) (show d≤33 by omega)
    omega
  have big:=Nat.mul_le_mul (show d≤33 by omega) (show d≤33 by omega)
  obtain ⟨cap,sm,lo',g,hs,_⟩:=use (by omega) (by omega)
  have aa:17≤a:=by apply Classical.byContradiction; intro z; exact impossible (by omega)
  have eq:d=33:=by
    rcases tt with w|w
    · have u:=Nat.mul_le_mul (Nat.mul_le_mul w (show t-2+d≤47 by omega)) (show d≤33 by omega)
      omega
    · exact w
  have u:=sm (by omega)
  have bad:=noDivisor g hs (show 3∣d from ⟨11,by omega⟩) (show 3∣s from ⟨5,by omega⟩)
  omega

#print axioms limits
end Rim994
