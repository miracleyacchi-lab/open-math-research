import Move753
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 140000
variable {a b e s j l d : ℕ}

theorem width754 (hs:110≤s) (up:a≤22*s) (ll:l+2=a+b)
    (high:b<4*((s+5)*(s+5))) (miss:s*s≤l+3*s+12) :
    76*(s*s)≤100*b ∧ 100*b≤438*(s*s) ∧ 80*(s+4)≤b := by
  have h:=Nat.mul_le_mul_left s hs
  refine ⟨by nlinarith only [hs,miss,up,ll,h],by nlinarith only [h,hs,high],?_⟩
  nlinarith only [hs,miss,up,ll,h]

theorem plan754 (hs:110≤s) (ha:3*s<a) (ab:a≤b) (up:a≤22*s)
    (ll:l+2=a+b) (lo:s*l≤e+60) (hi:e<(s+1)*l) (sq:100*b≤438*(s*s))
    (low:76*(s*s)≤100*b) (miss:s*s≤l+3*s+12) (large:80*(s+4)≤b) (choice:Choice752 s l b e j) :
    ∃ q:Fin b→ℕ,(∑ i,q i)=e+(j+1) ∧ (∀i,0<q i) ∧ Plan a b j q := by
  let d:=(e+j)/b+1
  have hj:j=s+2 ∨ j=s+3:=choice.imp And.left And.left
  have h:=Nat.mul_le_mul_left s hs
  have bp:0<b:=by omega
  have dh:d≤s+32:=by
    have v:=Nat.mul_le_mul_left (s+1) (show l≤22*s+b by omega)
    exact (Nat.div_lt_iff_lt_mul bp).mpr
      (by nlinarith only [hi,h,low,v,hs,show j≤s+3 by omega])
  have mid:a≤8*s → d≤s+12:=by
    intro g
    have v:=Nat.mul_le_mul_left (s+1) (show l≤8*s+b by omega)
    exact (Nat.div_lt_iff_lt_mul bp).mpr
      (by nlinarith only [hi,h,low,v,hs,show j≤s+3 by omega])
  have sm:a≤4*s → d≤s+6:=by
    intro g
    have v:=Nat.mul_le_mul_left (s+1) (show l≤4*s+b by omega)
    exact (Nat.div_lt_iff_lt_mul bp).mpr
      (by nlinarith only [hi,h,ll,g,miss,v,hs,show j≤s+3 by omega])
  have bill:j*j≤(b-1)*2:=by
    have x:=Nat.mul_le_mul (show j≤s+3 by omega) (show j≤s+3 by omega)
    rw [Nat.sub_mul,one_mul]
    have t:j*j+2≤b*2:=by nlinarith only [x,h,hs,low]
    omega
  by_cases full:j+1≤d
  · exact move753 hs ha up ab ll lo sq large choice bill rfl full dh sm mid
  have u:=Nat.mul_le_mul_left s (show b≤l by omega)
  have dl:s+1≤d:=Nat.succ_le_succ ((Nat.le_div_iff_mul_le bp).mpr (by omega))
  rcases choice with ⟨rfl,_⟩|⟨rfl,bw,pay,more⟩
  · exact plainCost752 hs ha ab up ll lo (by omega) bill dl (by omega) rfl
  have bound:(s+3)*b≤e+(s+3):=by
    have x:=Nat.mul_le_mul_left s (show 3*s+b≤l+1 by omega)
    rcases more with largeb|largee
    · nlinarith only [x,largeb,pay,hs,h]
    nlinarith only [x,bw,largee,hs,h]
  exact absurd (Nat.succ_le_succ ((Nat.le_div_iff_mul_le bp).mpr bound)) full
#print axioms plan754
end RectangularH3.Upper.Ridge
