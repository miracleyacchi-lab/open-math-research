import Cost752
import Rate751
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 17000000
set_option maxRecDepth 140000
variable {a b c e s j l d r : ℕ}

theorem cap755 (hs:110≤s) (miss:s*s≤l+3*s+12) :
    50*(2*(s+3))≤l ∧ 100*(s+1)*(2*s+5)≤214*l ∧
      100*(s+4)*(s+3)≤110*(l-3) := by
  have h:=Nat.mul_le_mul_left s hs
  have lp:3≤l:=by omega
  refine ⟨by omega,?_,?_⟩
  · nlinarith only [h,miss,hs]
  zify [lp]
  zify at h miss hs
  nlinarith only [h,miss,hs]

theorem charge755 (hs:110≤s) (miss:s*s≤l+3*s+12)
    (bl:b≤l) (hi:e+60<(s+1)*l) (choice:Choice752 s l b e j) :
    ∃ v,100*e+125*l+v*l≤100*(j+1)*l ∧ 2*v≤100*(j+1) ∧
       100*(j+1)*j≤v*(l-3) := by
  have fc:=cap755 hs miss
  have lp:3≤l:=by have z:=fc.1;linarith only [z,hs]
  have h:=Nat.mul_le_mul_left s hs
  have key:100*(s+2+1)*(s+2)≤110*(l-3):=by
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show s+2+1≤s+4 by omega))
      (show s+2≤s+3 by omega)) fc.2.2
  rcases choice with qs|qt
  · rw [qs.1]
    rcases qs.2 with cut|fee|⟨cut,fee⟩
    · refine ⟨75,by nlinarith only [hi],by linarith only [hs],?_⟩
      have t:100*(s+2+1)*(s+2)+225≤75*l:=by nlinarith only [cut,h,bl,hs]
      rw [Nat.mul_sub]
      exact Nat.le_sub_of_add_le t
    · exact ⟨110,by nlinarith only [fee,bl],by linarith only [hs],key⟩
    refine ⟨87,by nlinarith only [fee,bl],by linarith only [hs],?_⟩
    have t:100*(s+2+1)*(s+2)+261≤87*l:=by nlinarith only [cut,h,bl,hs]
    rw [Nat.mul_sub]
    exact Nat.le_sub_of_add_le t
  rw [qt.1]
  exact ⟨110,by nlinarith only [hi,lp],by linarith only [hs],fc.2.2⟩

theorem pay755 (hs:110≤s) (miss:s*s≤l+3*s+12)
    (cc:2*l≤c+54) (he:110*l≤e) (hi:e+60<(s+1)*l)
    (hj:j=s+2 ∨ j=s+3) : pay700 l e c j := by
  obtain ⟨wt,_,floor⟩:=cap755 hs miss
  have jp:j≤s+3:=by omega
  have bill:(j+1)*j≤2*l:=by
    have x:=Nat.mul_le_mul (show j+1≤s+4 by omega) jp
    rw [Nat.mul_assoc] at floor
    omega
  have k:e+2*l+60≤(j+1)*l:=by
    have x:=Nat.mul_le_mul_right l (show s+3≤j+1 by omega)
    nlinarith only [x,hi]
  have key:l+60≤j*l-e:=by rw [Nat.add_mul,one_mul] at k;omega
  have ccost:l*l≤(l+60)*(l-54):=by
    zify [show 54≤l by omega]
    zify at wt hs
    nlinarith only [wt,hs]
  refine ⟨?_,by omega,?_,ccost.trans (Nat.mul_le_mul key (by omega)),
    ccost.trans (Nat.mul_le_mul (by omega) (by omega))⟩
  · rw [show l-(j+1)+1=l-j by omega,Nat.mul_sub]
    omega
  have u:=Nat.mul_le_mul_right (e-l) (show e+2*l≤(j+1)*l by omega)
  have v:=Nat.mul_le_mul_left l (show 2*l≤e by omega)
  zify [show l≤e by omega] at u ⊢
  nlinarith only [u,v]

theorem screen755 (hs:110≤s) (miss:s*s≤l+3*s+12) (bl:b≤l)
    (cc:2*l≤c+54) (he:110*l≤e) (hi:e+60<(s+1)*l)
    (price:c*e≤r*l) (choice:Choice752 s l b e j) : screen705 l e c r j := by
  have hj:j=s+2 ∨ j=s+3:=choice.imp And.left And.left
  obtain ⟨wt,cap,_⟩:=cap755 hs miss
  obtain ⟨v,rate,slope,floor⟩:=charge755 hs miss bl hi choice
  refine rate751 (by omega) he (by omega) price (by omega) (by omega) rate slope floor ?_ (by omega)
  have x:=Nat.mul_le_mul (show e≤(s+1)*l by omega) (show 2*j-1≤2*s+5 by omega)
  have y:=Nat.mul_le_mul_right l cap
  nlinarith only [x,y]
#print axioms pay755
#print axioms screen755
end RectangularH3.Upper.Ridge
