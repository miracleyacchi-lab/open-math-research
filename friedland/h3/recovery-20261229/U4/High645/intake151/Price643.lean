import Supply642
namespace RectangularH3.Upper.Ridge
open Paper89 V24U2 SixCost.Source29
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 152000
variable {a b c s l e k r w : ℕ}

theorem cash643 (ha : 48≤a) (ll : l+2=a+b) (hs : 6≤s) (fit : 3*s<a)
    (wide : 4*((s+4)*(s+4))≤b) (top : e<(s+1)*l) (eq : r+e=a*b) :
    (s+1)*(s+1)*(a+s)+(s+3)*l≤r := by
  have d : 2*s+4≤a:=by omega
  have cap:=Nat.mul_le_mul_left (a-(2*s+4)) wide
  have ll2:=congrArg (fun t=>(2*s+4)*t) ll
  have base : (s+1)*(s+1)*(a+s)+(2*s+4)*l≤a*b:=by
    zify [d] at cap
    by_cases large : 13≤s
    · have f:=Nat.mul_le_mul_left (3*s*s+28*s+59) (show 3*s+1≤a by omega)
      have p:=Nat.mul_le_mul_left s large
      nlinarith only [cap,ll2,f,p,large]
    have f:=Nat.mul_le_mul_left (3*s*s+28*s+59) ha
    have p:=Nat.mul_le_mul_left (s*s) (show s≤12 by omega)
    nlinarith only [cap,ll2,f,p,hs,Nat.zero_le (s*s)]
  nlinarith only [base,eq,top]

theorem works643 (ha : 48≤a) (ab : a≤b) (ll : l+2=a+b)
    (cc : 2*l≤c+5) (hs : 6≤s) (fit : 3*s<a)
    (wide : 4*((s+4)*(s+4))≤b) (bottom : 6*l≤e)
    (low : s*l≤e+6) (high : e+6<(s+1)*l)
    (eq : r+e=a*b) (price : c*e≤r*l) : Test a b c r (s+3) := by
  have lens : L a b=l:=by unfold L;omega
  have pos : 94≤l:=by omega
  have top : e<(s+1)*l:=by omega
  have cash:=cash643 ha ll hs fit wide top eq
  obtain ⟨hi,cap,cost⟩:=broad pos cc bottom low high
  have z:=Nat.mul_le_mul_left s hs
  have right : 2*((s+3)*(s+3))≤b:=by nlinarith only [wide,hs,z]
  have width : 5*(s+3)≤b:=by nlinarith only [wide,hs,z]
  have reserve : e+(s+3+1)≤r := by
    rw [Nat.add_mul s 3 l] at cash
    rw [Nat.add_mul s 1 l,Nat.one_mul] at top
    omega
  have fund : e≤(s+3)*(l-(s+3)+1):=by
    rw [Nat.mul_add,Nat.mul_sub,Nat.mul_one];omega
  unfold Test
  dsimp only
  rw [lens,show a*b-r=e by omega]
  refine ⟨by omega,by omega,by omega,by omega,by omega,reserve,fund,?_⟩
  intro i
  unfold Paper89.cut
  split
  · exact large (by omega) (by omega) (by omega) hi.le cap cost price i.isLt
  next h =>
    have bound:=Nat.mul_le_mul_left ((s+1)*(s+1)) (show i.val≤a+s by omega)
    exact thin ha ll pos (by omega) (by omega) (by omega) width bottom hi top
      ((Nat.add_le_add_right bound _).trans cash) price i.isLt (by omega)
#print axioms works643
end RectangularH3.Upper.Ridge
