import Late532
import Columns531
namespace RectangularH3.Upper.Ridge
open Paper89
set_option Elab.async false
set_option maxHeartbeats 19000000
set_option maxRecDepth 158000
variable {a b c s l e d r p w : ℕ}

theorem alloc642 (ha : 48≤a) (ab : a≤b) (ll : l+2=a+b) (hs : 6≤s)
    (fit : 3*s<a) (wide : 4*((s+4)*(s+4))≤b)
    (lo : s*l≤e+6) (top : e<(s+1)*l) :
    Feasible a b e (s+2) := by
  have db : s≤(e+(s+2))/b := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<b)).mpr
    have z:=Nat.mul_le_mul_left s (show b≤l by omega)
    omega
  by_cases h : (e+(s+2))/b=s
  · exact tall ha ab ll hs fit lo h
  let d:=(e+(s+2))/b+1
  have dl : s+2≤d:=by unfold d;omega
  have dh : d≤2*s+2:=by
    have u:=(Nat.div_lt_iff_lt_mul (by omega : 0<b)).2
      (show e+(s+2)<(2*s+2)*b by
       have g:=Nat.mul_le_mul_left (s+1) (show l+2≤2*b by omega)
       nlinarith only [g,top,hs])
    unfold d;omega
  let n:=a-2*s-3
  have cost (k : ℕ) (fund : k*((s+2)*(d+1))≤b-1)
      (v : a-(s+2+1)≤k*n) (t : s+2≤k*n) :
      (s+2)*(s+2)+(s+2)*d*(a-(s+2+1))≤(b-1)*n := by
    have z1:=Nat.mul_le_mul_right n fund
    have z2:=Nat.mul_le_mul_left ((s+2)*d) v
    have z3:=Nat.mul_le_mul_left (s+2) t
    nlinarith only [z1,z2,z3]
  have bs : 1≤b:=by omega
  have z : (s+2)*(s+2)+(s+2)*d*(a-(s+2+1))≤(b-1)*n := by
    by_cases x : 3*s+3≤a
    · refine cost 2 ?_ (by unfold n;omega) (by unfold n;omega)
      have t:=Nat.mul_le_mul_left (s+2) (show d+1≤2*s+3 by omega)
      zify [bs] at wide t ⊢
      nlinarith only [wide,t,hs]
    have u : d≤s+2:=by
      have f : e+(s+2)<(s+2)*b:=by
        have g:=Nat.mul_le_mul_left (s+1) (show l≤3*s+b by omega)
        nlinarith only [top,g,wide,hs,Nat.zero_le (s*s)]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0<b)).2 f
    refine cost 3 ?_ (by unfold n;omega) (by unfold n;omega)
    have t:=Nat.mul_le_mul_left (s+2) (show d+1≤s+3 by omega)
    zify [bs] at wide t ⊢
    nlinarith only [wide,t,hs,Nat.zero_le (s*s)]
  have sj : (s+2)*(s+2)≤b-1:=by
    zify [bs] at wide ⊢
    nlinarith only [wide,hs,Nat.zero_le (s*s)]
  refine transport ha (by omega) (by omega : 2≤d) (by omega) rfl z sj (by omega)
    (by unfold n;omega) (by unfold n;omega) (by unfold n;omega) ?_
  by_cases h : d=s+2
  · rw [h,show s+2-1=s+1 by omega,show s+2+1-(s+1)=2 by omega]
    unfold n;omega
  have t:=Nat.mul_le_mul_right (d-1) (show s+2+1-(d-1)≤1 by omega)
  rw [one_mul] at t
  unfold n;omega
#print axioms alloc642
end RectangularH3.Upper.Ridge
