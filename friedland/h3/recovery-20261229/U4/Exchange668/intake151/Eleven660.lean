import Test659
import Narrow645
namespace RectangularH3.Upper.Paper89
open Backwards107
set_option Elab.async false
set_option maxHeartbeats 16500000
set_option maxRecDepth 149000
variable {a b c e : ℕ}

theorem supply660 (ha : 48≤a) (ab : a≤b) (hb : 195≤b)
    (bot : 8*(a+b-2)≤e) (top : e≤9*(a+b-2)) :
    Feasible a b e 10 := by
  let d:=(e+10)/b+1
  have low : 8≤(e+10)/b:=(Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hi : (e+10)/b<18:=(Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have dl : 9≤d:=by unfold d;omega
  have dh : d≤18:=by unfold d;omega
  by_cases small : d≤10
  · refine transport (j:=10) (d:=d) (n:=a-25) ha (by omega) (by omega) (by omega) rfl
      ?_ (by omega) (by decide) (by omega) (by omega) (by omega) ?_
    · have z:=Nat.mul_le_mul_right (a-25) (show 194≤b-1 by omega)
      have t:=Nat.mul_le_mul_right (a-(10+1)) (show 10*d≤100 by omega)
      omega
    rcases (show d=9 ∨ d=10 by omega) with h|h <;> rw [h] <;> omega
  by_cases mid : d≤15
  · refine transport (j:=10) (d:=d) (n:=a-15) ha (by omega) (by omega) (by omega) rfl
      ?_ (by omega) (by decide) (by omega) (by omega) (by omega) ?_
    · have z:=Nat.mul_le_mul_right (a-15) (show 194≤b-1 by omega)
      have t:=Nat.mul_le_mul_right (a-(10+1)) (show 10*d≤150 by omega)
      omega
    rcases (show d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 by omega) with h|h|h|h|h <;> rw [h] <;> omega
  have bd : 15*b≤e+10:=(Nat.le_div_iff_mul_le (by omega)).mp (by unfold d at mid;omega)
  refine transport (j:=10) (d:=d) (n:=a-18) ha (by omega) (by omega) (by omega) rfl
    ?_ (by omega) (by decide) (by omega) (by omega) (by omega) ?_
  · have z:=Nat.mul_le_mul_right (a-18) (show 194≤b-1 by omega)
    have t:=Nat.mul_le_mul_right (a-(10+1)) (show 10*d≤180 by omega)
    omega
  rw [show 10+1-(d-1)=0 by omega,Nat.zero_mul];omega

theorem eleven660 (ha : 48≤a) (ab : a≤b) (hb : 195≤b) (lo : L a b<c)
    (bot : 8*L a b≤deficit a b c) (top : deficit a b c≤9*L a b) :
    Paper89.ready a b c 10 :=
  ⟨by omega,by omega,supply660 ha ab hb bot top,(test659 ha ab hb lo bot top).2 hb⟩
#print axioms eleven660
end RectangularH3.Upper.Paper89
