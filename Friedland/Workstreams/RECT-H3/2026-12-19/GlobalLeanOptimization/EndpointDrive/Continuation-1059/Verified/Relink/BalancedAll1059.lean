import BalancedZero1059
import BalancedOne1059
import BalancedTwo1059
import BalancedThree1059
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace RectangularH3.Backwards107

theorem variable_balanced_all_grid1059 {a m p t : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m) :
    GridSpan a (2*m+p) (2*m+p+a-2+t) (expected a (2*m+p) (2*m+p+a-2+t)) := by
  have hD : 8≤2*a-4 := by omega
  have h1 : (a*t)*8≤(a*t)*(2*a-4) := Nat.mul_le_mul_left _ hD
  have h2 : 4*t≤a*t := Nat.mul_le_mul_right t (by omega)
  have h3 : (4*t)*t≤(a*t)*t := Nat.mul_le_mul_right t h2
  have hE : a*t*(2*a-4+t)=(a*t)*(2*a-4)+(a*t)*t := Nat.mul_add _ _ _
  have h4 : 4*((a+t)*(a+t))=4*(a*a)+(a*t)*8+(4*t)*t := by ring
  have hm' : 4*((a+t)*(a+t))≤m := by rw [h4]; omega
  let s:=(2*p+t)/4
  have h := Nat.div_add_mod (2*p+t) 4
  have hh := Nat.mod_lt (2*p+t) (by decide : 0<4)
  have hR : 2*p+t=4*s ∨ 2*p+t=4*s+1 ∨ 2*p+t=4*s+2 ∨ 2*p+t=4*s+3 := by
    dsimp [s]
    omega
  rcases hR with h|h|h|h
  · exact variable_balanced_zero_grid1059 ha hp ht h hm hm'
  · exact variable_balanced_one_grid1059 ha hp ht h hm hm'
  · exact variable_balanced_two_grid1059 ha hp ht h hm hm'
  · exact variable_balanced_three_grid1059 ha hp ht h hm hm'

def balancedVariableHit1059 : Scope := fun a b c =>
  ∃ m p t : ℕ, 7≤a ∧ p≤1 ∧ 6≤t ∧ b=2*m+p ∧ c=b+a-2+t ∧
    a*t*(2*a-4+t)+4*(a*a)≤m

theorem valid_balanced_variable1059 : Valid balancedVariableHit1059 := by
  intro a b c hs h
  obtain ⟨m,p,t,ha,hp,ht,hb,hc,hm⟩ := h
  subst b
  subst c
  exact variable_balanced_all_grid1059 ha hp ht hm

#print axioms variable_balanced_all_grid1059
#print axioms valid_balanced_variable1059
end RectangularH3.Backwards107
