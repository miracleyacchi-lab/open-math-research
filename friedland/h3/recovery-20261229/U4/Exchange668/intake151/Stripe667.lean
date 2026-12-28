import Test666
import Narrow645
namespace RectangularH3.Upper.Paper89
open Backwards107
set_option Elab.async false
set_option maxHeartbeats 16500000
set_option maxRecDepth 149000
variable {a b c e : ℕ}

theorem supply667 (ha : 48≤a) (ab : a≤b) (hb : 350≤b)
    (bot : 10*(a+b-2)≤e) (top : e≤11*(a+b-2)) :
    Feasible a b e 12 := by
  let d:=(e+12)/b+1
  have low : 10≤(e+12)/b:=(Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hi : (e+12)/b<22:=(Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have dl : 11≤d:=by unfold d;omega
  have dh : d≤22:=by unfold d;omega
  by_cases small : d≤12
  · refine transport (j:=12) (d:=d) (n:=a-31) ha (by omega) (by omega) (by omega) rfl
      ?_ (by omega) (by decide) (by omega) (by omega) (by omega) ?_
    · have z:=Nat.mul_le_mul_right (a-31) (show 349≤b-1 by omega)
      have t:=Nat.mul_le_mul_right (a-(12+1)) (show 12*d≤144 by omega)
      omega
    rcases (show d=11 ∨ d=12 by omega) with h|h <;> rw [h] <;> omega
  by_cases mid : d≤17
  · refine transport (j:=12) (d:=d) (n:=a-17) ha (by omega) (by omega) (by omega) rfl
      ?_ (by omega) (by decide) (by omega) (by omega) (by omega) ?_
    · have z:=Nat.mul_le_mul_right (a-17) (show 349≤b-1 by omega)
      have t:=Nat.mul_le_mul_right (a-(12+1)) (show 12*d≤204 by omega)
      omega
    rcases (show d=13 ∨ d=14 ∨ d=15 ∨ d=16 ∨ d=17 by omega) with h|h|h|h|h <;> rw [h] <;> omega
  have bd : 17*b≤e+12:=(Nat.le_div_iff_mul_le (by omega)).mp (by unfold d at mid;omega)
  refine transport (j:=12) (d:=d) (n:=a-22) ha (by omega) (by omega) (by omega) rfl
    ?_ (by omega) (by decide) (by omega) (by omega) (by omega) ?_
  · have z:=Nat.mul_le_mul_right (a-22) (show 349≤b-1 by omega)
    have t:=Nat.mul_le_mul_right (a-(12+1)) (show 12*d≤264 by omega)
    omega
  rw [show 12+1-(d-1)=0 by omega,Nat.zero_mul];omega

theorem stripe667 (ha : 48≤a) (ab : a≤b) (hb : 350≤b) (lo : L a b<c)
    (bot : 10*L a b≤deficit a b c) (top : deficit a b c≤11*L a b) :
    Paper89.ready a b c 12 :=
  ⟨by omega,by omega,supply667 ha ab hb bot top,(test666 ha ab hb lo bot top).2 hb⟩
#print axioms stripe667
end RectangularH3.Upper.Paper89
