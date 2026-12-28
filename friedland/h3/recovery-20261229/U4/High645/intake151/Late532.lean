import Pencil530
namespace RectangularH3.Upper.Ridge
open Paper89 V24U2 SixCost.Source29
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 152000
variable {a b c s l e k r w : ℕ}

theorem allowance (ha : 48≤a) (ll : l+2=a+b) (hs : 6≤s) (fit : 3*s<a)
    (wide : 8*((s+1)*(s+1))≤b) (top : e<(s+1)*l) (eq : r+e=a*b) :
    (s+1)*(s+1)*(a+s)+(s+3)*l≤r := by
  have z:=Nat.mul_le_mul_left s hs
  have cost : 12*(2*s+4)≤b := by nlinarith only [z,wide,hs]
  have u:=Nat.mul_le_mul_right b (show 4*(2*s+4)≤3*a by omega)
  have v:=Nat.mul_le_mul_left a cost
  have f:=Nat.mul_le_mul wide (show 3*(a+s)≤4*a by omega)
  have p:=congrArg (fun i=>(2*s+4)*i) ll
  nlinarith only [u,v,f,p,eq,top,hs]

theorem broad (hl : 94≤l) (cc : 2*l≤c+5)
    (bottom : 6*l≤e) (low : s*l≤e+6) (high : e+6<(s+1)*l) :
    e+2*l<(s+3)*l ∧ (s+3)*l≤2*e ∧ l*l≤((s+3)*l-e-l)*(c-l) := by
  rw [Nat.add_mul s 3 l]
  rw [Nat.add_mul s 1 l,Nat.one_mul] at high
  refine ⟨by omega,by omega,?_⟩
  have z:=Nat.mul_le_mul (show l+6≤s*l+3*l-e-l by omega) (show l-5≤c-l by omega)
  refine le_trans ?_ z
  zify [show 5≤l by omega]
  nlinarith only [hl]

theorem thin (ha : 48≤a) (ll : l+2=a+b) (hl : 94≤l) (cc : l<c) (hk : 8≤k)
    (right : 2*(k*k)≤b+2) (width : 5*k≤b)
    (bottom : 6*l≤e) (high : e+2*l<k*l) (top : e<(s+1)*l)
    (cap : (s+1)*(s+1)*w+k*l≤r) (price : c*e≤r*l)
    (cut : w<l) (small : w<k-1+(a-1)) :
    twoTests e c r w (k*(l-w-(k-1))) := by
  have lens : L a b=l:=by unfold L;omega
  have orth : 3*(e*e)<(3*k-2)*l*(e-l) := by
    have t:=Nat.mul_le_mul_right (e-l) (show 3*e+4*l≤(3*k-2)*l by
      rw [Nat.sub_mul,Nat.mul_assoc];omega)
    have g:=Nat.mul_lt_mul_of_pos_right (show 4*l<e by omega) (show 0<l by omega)
    zify [show l≤e by omega,show 2≤3*k by omega] at t ⊢
    nlinarith only [t,g]
  have slope:=halfSlope (w:=w) ha hk right width
  unfold SixCost.Source29.slope at slope
  rw [lens,if_neg (by omega)] at slope
  apply (exactTwo (by omega) (show w≤e by omega)).2
  intro p wp pe
  refine scaledAt (by omega) (by omega) orth ?_ price cut wp pe slope
  intro t
  have up : p≤(s+1)*w := by
    apply Nat.le_of_mul_le_mul_left (c:=l) _ (by omega)
    nlinarith only [t,Nat.mul_le_mul_right w top.le]
  have z:=Nat.mul_le_mul up top.le
  have d:=Nat.mul_le_mul_right l cap
  have g:=Nat.mul_le_mul (show 3*k-2≤3*k by omega) (Nat.sub_le l w)
  have h:=Nat.mul_le_mul_right l g
  nlinarith only [z,d,h]

theorem works (ha : 48≤a) (ab : a≤b) (ll : l+2=a+b)
    (cc : 2*l≤c+5) (hs : 6≤s) (fit : 3*s<a)
    (wide : 8*((s+1)*(s+1))≤b) (bottom : 6*l≤e)
    (low : s*l≤e+6) (high : e+6<(s+1)*l)
    (eq : r+e=a*b) (price : c*e≤r*l) : Test a b c r (s+3) := by
  have lens : L a b=l:=by unfold L;omega
  have pos : 94≤l:=by omega
  have top : e<(s+1)*l:=by omega
  have cash:=allowance ha ll hs fit wide top eq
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
#print axioms works
end RectangularH3.Upper.Ridge
