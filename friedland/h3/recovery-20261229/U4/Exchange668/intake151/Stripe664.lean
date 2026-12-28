import Test663
import Narrow645
namespace RectangularH3.Upper.Paper89
open Backwards107
set_option Elab.async false
set_option maxHeartbeats 16500000
set_option maxRecDepth 149000
variable {a b c e : ℕ}

theorem supply664 (ha : 48≤a) (ab : a≤b) (hb : 245≤b)
    (bot : 9*(a+b-2)≤e) (top : e≤10*(a+b-2)) :
    Feasible a b e 11 := by
  let d:=(e+11)/b+1
  have low : 9≤(e+11)/b:=(Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hi : (e+11)/b<20:=(Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have dl : 10≤d:=by unfold d;omega
  have dh : d≤20:=by unfold d;omega
  by_cases small : d≤11
  · refine transport (j:=11) (d:=d) (n:=a-28) ha (by omega) (by omega) (by omega) rfl
      ?_ (by omega) (by decide) (by omega) (by omega) (by omega) ?_
    · have z:=Nat.mul_le_mul_right (a-28) (show 244≤b-1 by omega)
      have t:=Nat.mul_le_mul_right (a-(11+1)) (show 11*d≤121 by omega)
      omega
    rcases (show d=10 ∨ d=11 by omega) with h|h <;> rw [h] <;> omega
  by_cases mid : d≤16
  · refine transport (j:=11) (d:=d) (n:=a-16) ha (by omega) (by omega) (by omega) rfl
      ?_ (by omega) (by decide) (by omega) (by omega) (by omega) ?_
    · have z:=Nat.mul_le_mul_right (a-16) (show 244≤b-1 by omega)
      have t:=Nat.mul_le_mul_right (a-(11+1)) (show 11*d≤176 by omega)
      omega
    rcases (show d=12 ∨ d=13 ∨ d=14 ∨ d=15 ∨ d=16 by omega) with h|h|h|h|h <;> rw [h] <;> omega
  have bd : 16*b≤e+11:=(Nat.le_div_iff_mul_le (by omega)).mp (by unfold d at mid;omega)
  refine transport (j:=11) (d:=d) (n:=a-20) ha (by omega) (by omega) (by omega) rfl
    ?_ (by omega) (by decide) (by omega) (by omega) (by omega) ?_
  · have z:=Nat.mul_le_mul_right (a-20) (show 244≤b-1 by omega)
    have t:=Nat.mul_le_mul_right (a-(11+1)) (show 11*d≤220 by omega)
    omega
  rw [show 11+1-(d-1)=0 by omega,Nat.zero_mul];omega

theorem stripe664 (ha : 48≤a) (ab : a≤b) (hb : 245≤b) (lo : L a b<c)
    (bot : 9*L a b≤deficit a b c) (top : deficit a b c≤10*L a b) :
    Paper89.ready a b c 11 :=
  ⟨by omega,by omega,supply664 ha ab hb bot top,(test663 ha ab hb lo bot top).2 hb⟩
#print axioms stripe664
end RectangularH3.Upper.Paper89
