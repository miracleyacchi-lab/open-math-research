import Root816
import Limit817
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 150000
variable {a b c s : ℕ}

theorem plateau818 (ha:48≤a) (ab:a≤b) (edge:L a b+5≤c)
    (ss:11≤s) (top:s≤15) (hl:216≤L a b) (check:Mini.book812 s=true) (cap:b<cut s) (limit:b≤316) (fit:3*s<a)
    (w:3*s*(a-20)≤(a-3*s)*b+216) (miss:s*s≤L a b+3*s+12)
    (cc:2*L a b<c+54) (big:8*L a b<deficit a b c)
    (lo:s*L a b≤deficit a b c+72) (hi:deficit a b c+72<(s+1)*L a b)
    (lastc:c=expected a b c*L a b/deficit a b c) :
    GridSpan a b c (expected a b c) := by
  by_contra bad
  have hs:8≤s:=by omega
  have ht:s≤18:=by omega
  have gapA:3*(s+1)<a:=by
    by_contra! z
    have si:15≤s:=by omega
    have u:=Nat.mul_le_mul (show a-3*s≤3 by omega) limit
    have v:=Nat.mul_le_mul (show 45≤3*s by omega) (show 28≤a-20 by omega)
    omega
  have ll:L a b+2=a+b:=by unfold L;omega
  have v:=Nat.mul_le_mul_left s hs
  have lp:106≤L a b:=by omega
  have past:=left784 ha ab (by omega) big bad
  obtain ⟨base,last⟩:=limit784 (by omega:8≤s) (by omega) lp lo hi past
  have eq:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have x:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
  have price:c*deficit a b c≤expected a b c*L a b:=by nlinarith only [x,congrArg (fun t=>c*t) eq]
  obtain ⟨j,h,hj,ee,low,high,cost,cash⟩:=select797 hs ht hl base lo hi
  have core:Within s j a b (L a b) (deficit a b c) h:=
    ⟨ab,by omega,w,miss,ll,ee,low,high⟩
  have fl:floor783 s j≤L a b:=by
    unfold floor783
    split
    · omega
    rename_i ne
    have z:j=s+3:=by omega
    have y:= (front797 hs ht hl base).2.2.2
    have hi':h≤L a b+(s+3)*(s+4)+L a b/(s-2)+1:=by
      unfold Fine.high at high
      rw [if_neg ne,z,show s+3+1=s+4 by omega] at high
      exact high
    rw [z,Nat.add_mul] at ee
    exact Nat.sub_le_iff_le_add.mpr (last (by omega))
  obtain ⟨pay,small⟩:=ready797 hs ht hl base cc.le lo hi price hj ee cost cash
  have rich:3*deficit a b c≤2*expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    nlinarith only [price,Nat.mul_le_mul_right (deficit a b c) (show 3*L a b≤2*c by omega)]
  have record:Table809 a b c (L a b) (deficit a b c) j:=
    ⟨ha,ab,edge,big,by omega,by omega,rfl,rfl,lastc,by omega,price⟩
  have spare:j*L a b-a*b*L a b/(3*L a b-53)≤h:=by
    have z:deficit a b c≤a*b*L a b/(3*L a b-53):=by
      apply (Nat.le_div_iff_mul_le (by omega:0<3*L a b-53)).mpr
      have h1:=Nat.mul_le_mul_left (deficit a b c) (show 3*L a b-53≤c+L a b by omega)
      nlinarith only [h1,price,congrArg (fun t=>t*L a b) eq]
    omega
  have plan:=use817 core fl hl record spare cost bad check ha fit cap hj
  exact bad (plan705 (j:=j) (by omega) ab edge (by omega) (by omega) (by omega)
    (by omega) (by omega) plan pay small)


#print axioms plateau818
end RectangularH3.Upper.Ridge
