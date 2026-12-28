import Sixty
namespace RectangularH3.Upper.Ridge
open Paper89
set_option Elab.async false
set_option maxHeartbeats 19000000
set_option maxRecDepth 158000
variable {a b c s l e d r p w : ℕ}

/-- When d=s+1 the short columns can have capacity zero. In this case the
actual remainder supplies at least 2(s+2)^2 tall columns on its own. -/
theorem tall (ha : 48≤a) (_ab : a≤b) (ll : l+2=a+b)
    (hs : 6≤s) (fit : 3*s<a) (lo : s*l≤e+6)
    (hd : (e+(s+2))/b=s) : Feasible a b e (s+2) := by
  let x:=(e+(s+2))%b
  let n:=a-1-2*s
  have num : 2*((s+2)*(s+2))≤x := by
    have eq : b*s+x=e+(s+2):=by
      simpa only [hd] using Nat.div_add_mod (e+(s+2)) b
    have z:=congrArg (fun u=>s*u) ll
    have room : 2*((s+2)*(s+2))+s+4≤s*a := by
      by_cases ten : 10≤s
      · nlinarith only [Nat.mul_le_mul_left s (show 3*s+1≤a by omega),
          Nat.mul_le_mul_left s ten,ten]
      nlinarith only [Nat.mul_le_mul_left s ha,
        Nat.mul_le_mul_left s (show s≤9 by omega),hs]
    nlinarith only [eq,z,room,lo]
  have paid : (s+2)*(s+2)+(s+2)*(s+1)*(a-(s+2+1))≤x*n := by
    have hx:=Nat.mul_le_mul_right n num
    have h:=(Nat.mul_le_mul_left (s+2) (show s+2+(s+1)*(a-(s+2+1))≤2*(s+2)*n by
      have z:=Nat.mul_le_mul_left (s+1) (show a-(s+2+1)≤2*n by unfold n;omega)
      nlinarith only [z,show s+2≤2*n by unfold n;omega]))
    nlinarith only [hx,h]
  have vn : n≤V a (s+2) (s+1) (s+1) := by
    unfold V n
    rw [show s+2+1-(s+1)=2 by omega,show s+1-1=s by omega]
    omega
  have pn : 1≤P a (s+2) (s+1) (s+1):=
    le_min ((show 1≤n by unfold n;omega).trans vn) (by omega)
  have un : n≤U a (s+2) (s+1) (s+1):=le_min vn (by unfold n;omega)
  have xn : n≤H a (s+2) (s+1) (s+1):=le_min vn (un.trans (Nat.le_add_left _ _))
  unfold Feasible
  dsimp only
  rw [hd,show s+2+1-(s+1)=2 by omega,show s+1-1=s by omega,
    show s+2+1-s=3 by omega]
  unfold after
  refine ⟨by omega,by omega,by omega,fun _=>by omega,?_,?_,?_⟩
  · exact le_trans (show (s+2)*(s+2)≤x*1 by omega)
      (le_trans (Nat.mul_le_mul_left x pn) (Nat.le_add_right _ _))
  · exact le_trans ((Nat.le_add_left _ _).trans paid)
      (le_trans (Nat.mul_le_mul_left x un) (Nat.le_add_right _ _))
  exact paid.trans ((Nat.mul_le_mul_left x xn).trans (Nat.le_add_right _ _))

theorem allocation (ha : 48≤a) (ab : a≤b) (ll : l+2=a+b) (hs : 6≤s)
    (fit : 3*s<a) (wide : 8*((s+1)*(s+1))≤b)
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
  have fund : 3*((s+2)*(d+1))≤b-1 := by
    have t:=Nat.mul_le_mul_left (s+2) (show d+1≤2*s+3 by omega)
    have slack:=Nat.mul_le_mul_left s hs
    have b0:1≤b:=by omega
    zify [b0] at wide t slack hs ⊢
    nlinarith only [wide,t,slack,hs]
  have z : (s+2)*(s+2)+(s+2)*d*(a-(s+2+1))≤(b-1)*n := by
    have z1:=Nat.mul_le_mul_right n fund
    have z2:=Nat.mul_le_mul_left ((s+2)*d) (show a-(s+2+1)≤3*n by unfold n;omega)
    have z3:=Nat.mul_le_mul_left (s+2) (show s+2≤3*n by unfold n;omega)
    nlinarith only [z1,z2,z3]
  have sj : (s+2)*(s+2)≤b-1:=by
    have t:=Nat.mul_le_mul_left (s+2) dl
    rw [Nat.mul_add,Nat.mul_one] at fund
    omega
  refine transport ha (by omega) (by omega : 2≤d) (by omega) rfl z sj (by omega)
    (by unfold n;omega) (by unfold n;omega) (by unfold n;omega) ?_
  by_cases h : d=s+2
  · rw [h,show s+2-1=s+1 by omega,show s+2+1-(s+1)=2 by omega]
    unfold n;omega
  have t:=Nat.mul_le_mul_right (d-1) (show s+2+1-(d-1)≤1 by omega)
  rw [one_mul] at t
  unfold n;omega
#print axioms allocation
end RectangularH3.Upper.Ridge
