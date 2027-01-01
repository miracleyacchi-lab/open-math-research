import U2Stage49
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.ThirdV
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 50000
variable {a b c r d e l m j w p t : ℕ}

theorem numbers50 (hb:97≤b) (ab:a≤b) (asp:5*b≤16*a) (ll:l+2=a+b)
    (eq:e=l+d) (sm:3*d<l) (gap:b-a≤2*d+m) (md:m*d≤e)
    (up:e<(m+1)*d) (lo:m+1≤d) :
    let j:=m+2
    let t:=j*j+2-(e+j)
    4*j+1≤a ∧ 6*j+1≤b ∧ 6≤j ∧ t≤2*j ∧ e+t+j<3*b ∧
      t≤a-(j+1) ∧ e≤2*((b-(j+1))+(a-(j+1)-t)) ∧ j*j+2≤e+t+j := by
  have small:4≤m:=by
    by_contra! h
    have x:=Nat.mul_le_mul_right d (show m+1≤4 by omega)
    omega
  have jb:6*(m+2)+1≤b:=by
    by_cases h:15≤m
    · have :=Nat.mul_le_mul_right d h;omega
    omega
  have ja:4*(m+2)+1≤a:=by
    by_cases h:13≤m
    · have :=Nat.mul_le_mul_right d h;omega
    by_cases h:12≤m
    · have :=Nat.mul_le_mul_right d h;omega
    by_cases h:10≤m
    · have :=Nat.mul_le_mul_right d h;omega
    by_cases h:8≤m
    · have :=Nat.mul_le_mul_right d h;omega
    by_cases h:6≤m
    · have :=Nat.mul_le_mul_right d h;omega
    omega
  have add:(m+2)*(m+2)+2≤e+(m+2)+2*(m+2):=by
    nlinarith only [md,Nat.mul_le_mul_left m lo]
  have width:4*(m+2)+2*(2*(m+2))+d≤l:=by
    by_cases h:11≤m
    · have :=Nat.mul_le_mul_right d h;omega
    by_cases h:7≤m
    · have :=Nat.mul_le_mul_right d h;omega
    omega
  have top:e+3*(m+2)<3*b:=by
    by_cases h:5≤m
    · have :=Nat.mul_le_mul_right d h;omega
    omega
  dsimp only
  omega

theorem package50 (hb:97≤b) (ab:a≤b) (asp:5*b≤16*a) (ll:l+2=a+b)
    (eq:e=l+d) (sm:3*d<l) (gap:b-a≤2*d+m) (md:m*d≤e)
    (up:e<(m+1)*d) (lo:m+1≤d) (vol:r+e=a*b) :
    let j:=m+2
    let t:=j*j+2-(e+j)
    0<j ∧ j+1<a ∧ j+1+t≤r ∧ t≤a-(j+1) ∧ e≤2*((b-(j+1))+(a-(j+1)-t)) ∧
    Bank29.Feasible a b (e+t) j ∧ (j+1)*e≤r ∧ e*e≤r*min d l ∧ e*e≤(j+1)*d*l:=by
  let j:=m+2
  let t:=j*j+2-(e+j)
  obtain ⟨ja,jb,hj,ta,top,tr,sz,fund⟩:=numbers50 hb ab asp ll eq sm gap md up lo
  have fit:=hall_iff.mp (feasible49 ja jb (by omega) (show b≤e+t by omega) top fund)
  have wide:(j+1)*e≤r:=by
    have w:=Nat.mul_le_mul_right b (show (j+2)*3≤a by omega)
    have v:=Nat.mul_le_mul_left (j+2) (show e≤3*b by omega)
    nlinarith only [vol,w,v]
  have kr:j+1+t≤r:=by
    have w:=Nat.mul_le_mul_left (j+1) (show 3≤e by omega)
    have wt:t≤2*j:=ta
    omega
  have pr:e*e≤(j+1)*d*l:=by
    unfold j
    nlinarith only [congrArg (fun z=>e*z) eq,Nat.mul_le_mul_right l up.le,
      Nat.mul_le_mul_right d (show e≤2*l by omega)]
  have rm:e*e≤r*min d l:=by
    rw [Nat.min_eq_left (show d≤l by omega)]
    apply pr.trans
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left (j+1) (show l≤e by omega)).trans wide)
  exact ⟨by omega,by omega,kr,tr,sz,fit,wide,rm,pr⟩
#print axioms numbers50
#print axioms package50
end RectangularH3.U2Jan
