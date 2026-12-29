import Cost746
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 140000
variable {a b e s j l d : ℕ}

theorem select747 (s l b e:ℕ) : ∃ j,Choice746 s l b e j := by
  by_cases z:13*(s*s)≤10*b ∨ 100*e≤100*(s*l)+77*b
  · exact ⟨s+2,.inl ⟨rfl,z⟩⟩
  push Not at z
  exact ⟨s+3,.inr ⟨rfl,z.1.le,z.2.le⟩⟩

theorem width747 (hs:1000≤s) (up:a≤22*s) (ll:l+2=a+b)
    (high:b<4*((s+5)*(s+5))) (miss:s*s≤l+3*s+12) :
    97*(s*s)≤100*b ∧ 20*b≤81*(s*s) ∧ 100*s≤b := by
  have h:=Nat.mul_le_mul_left s hs
  refine ⟨by nlinarith only [hs,miss,up,ll,h],by nlinarith only [h,hs,high],?_⟩
  nlinarith only [hs,miss,up,ll,h]

theorem plan747 (hs:1000≤s) (ha:3*s<a) (ab:a≤b) (up:a≤22*s)
    (ll:l+2=a+b) (lo:s*l≤e+60) (hi:e<(s+1)*l) (sq:20*b≤81*(s*s))
    (low:97*(s*s)≤100*b) (large:100*s≤b) (choice:Choice746 s l b e j) :
    ∃ q:Fin b→ℕ,(∑ i,q i)=e+(j+1) ∧ (∀i,0<q i) ∧ Plan a b j q := by
  let d:=(e+j)/b+1
  have hj:j=s+2 ∨ j=s+3:=choice.imp And.left And.left
  have h:=Nat.mul_le_mul_left s hs
  have bp:0<b:=by omega
  have dh:d≤s+24:=by
    have v:=Nat.mul_le_mul_left (s+1) (show l≤22*s+b by omega)
    exact (Nat.div_lt_iff_lt_mul bp).mpr
      (by nlinarith only [hi,h,low,v,hs,show j≤s+3 by omega])
  have bill:j*j≤(b-1)*2:=by
    have x:=Nat.mul_le_mul (show j≤s+3 by omega) (show j≤s+3 by omega)
    rw [Nat.sub_mul,one_mul]
    have t:j*j+2≤b*2:=by nlinarith only [x,h,hs,low]
    omega
  by_cases full:j+1≤d
  · exact move746 hs ha up ab ll lo sq large choice bill rfl full dh
  have u:=Nat.mul_le_mul_left s (show b≤l by omega)
  have dl:s+1≤d:=Nat.succ_le_succ ((Nat.le_div_iff_mul_le bp).mpr (by omega))
  rcases choice with ⟨rfl,_⟩|⟨rfl,bw,pay⟩
  · exact plainCost746 hs ha ab up ll lo (by omega) bill dl (by omega) rfl
  have bound:(s+3)*b≤e+(s+3):=by
    have x:=Nat.mul_le_mul_left s (show 3*s+b≤l+1 by omega)
    nlinarith only [x,bw,pay,hs,h]
  exact absurd (Nat.succ_le_succ ((Nat.le_div_iff_mul_le bp).mpr bound)) full
#print axioms plan747
end RectangularH3.Upper.Ridge
