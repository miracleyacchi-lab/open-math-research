import Finance826
import Root821
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 16500000
set_option maxRecDepth 150000
variable {a b c:ℕ}

theorem fifteen827 (ha:48≤a) (ab:a≤b) (edge:L a b+5≤c)
    (aa:a≤108) (bb:b≤169) (lt:L a b≤215)
    (w:3*15*(a-20)≤(a-3*15)*b+216) (miss:15*15≤L a b+3*15+12)
    (cc:2*L a b<c+54) (big:8*L a b<deficit a b c)
    (lo:15*L a b≤deficit a b c+72) (hi:deficit a b c+72<16*L a b)
    (lastc:c=expected a b c*L a b/deficit a b c) :
    GridSpan a b c (expected a b c) := by
  by_contra bad
  have ll:L a b+2=a+b:=by unfold L;omega
  have past:=left784 ha ab (by omega) big bad
  have u:=(limit784 (s:=15) (by decide) (by decide) (by omega) lo hi past).1
  have lp:200≤L a b:=by omega
  have high:=edge826 lo hi lp lt past
  have eq:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have x:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
  have price:c*deficit a b c≤expected a b c*L a b:=by nlinarith only [x,congrArg (fun t=>c*t) eq]
  have rich:3*deficit a b c≤2*expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    nlinarith only [price,Nat.mul_le_mul_right (deficit a b c) (show 3*L a b≤2*c by omega)]
  let h:=17*L a b-deficit a b c
  have ee:deficit a b c+h=17*L a b:=by unfold h;omega
  have core:Within 15 17 a b (L a b) (deficit a b c) h:=by
    refine ⟨ab,by decide,w,miss,ll,ee,?_,?_⟩
    · simp only [Fine.low,show 17=15+2 by rfl,if_true,max_le_iff];omega
    · simp only [Fine.high,show 17=15+2 by rfl,if_true];omega
  have record:Table809 a b c (L a b) (deficit a b c) 17:=
    ⟨ha,ab,edge,big,by decide,by omega,rfl,rfl,lastc,by omega,price⟩
  have spare:deficit a b c≤a*b*L a b/(3*L a b-53):=by
    apply (Nat.le_div_iff_mul_le (by omega:0<3*L a b-53)).mpr
    have h1:=Nat.mul_le_mul_left (deficit a b c) (show 3*L a b-53≤c+L a b by omega)
    nlinarith only [h1,price,congrArg (fun t=>t*L a b) eq]
  have fl:Mini.start822 a b (L a b)≤h:=by unfold Mini.start822;omega
  have plan:=rows825 record core aa bb lp lt fl (by omega) bad
  obtain ⟨pay,small⟩:=ready826 lp lt cc lo high price ee
  exact bad (plan705 (j:=17) (by omega) ab edge (by omega) (by omega) (by omega)
    (by omega) (by omega) plan pay small)
#print axioms fifteen827
end RectangularH3.Upper.Ridge
