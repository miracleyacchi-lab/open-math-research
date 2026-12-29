import Root856
import Pilot857
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange Mini.Flight
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 154000
variable {a b j e x y l c r t : ℕ}

theorem slope860 (lp:0<l) (big:2*l≤e) (ey:e≤y) {h k:ℕ}
    (endpt:h*(y*y)≤k*(y-l)) : h*(e*e)≤k*(e-l) := by
  have diff:e*e*(y-l)≤y*y*(e-l):=by
    have p:=Nat.mul_le_mul (show l≤e-l by omega) (show l≤y-l by omega)
    zify [show l≤e by omega,show l≤y by omega] at p ⊢
    have v:=mul_nonneg (show (0:ℤ)≤(y:ℤ)-e by omega) (sub_nonneg.mpr p)
    linarith only [v]
  apply Nat.le_of_mul_le_mul_right _ (show 0<y-l by omega)
  nlinarith only [Nat.mul_le_mul_left h diff,Nat.mul_le_mul_right (e-l) endpt]

theorem rate860 (lp:107≤l) (big:8*l<e) (ey:e≤y) (jt:j≤15)
    (v:2*(y*y)+(j+1)*(y-l)*(2*j+3)≤(j+1)*(y-l)*(2*l)) :
    2*(e*e)+(j+1)*(e-l)*(2*j+3)≤(j+1)*(e-l)*(2*l) ∧
    e≤(j+1)*(l-j) ∧ e*e≤(j+1)*l*(e-l) := by
  have v':2*(y*y)≤((j+1)*(2*l-(2*j+3)))*(y-l):=by
    zify [show l≤y by omega,show 2*j+3≤2*l by omega] at v ⊢
    linarith only [v]
  have w:=slope860 (by omega) (by omega) ey v'
  have rate:2*(e*e)+(j+1)*(e-l)*(2*j+3)≤(j+1)*(e-l)*(2*l):=by
    zify [show l≤e by omega,show 2*j+3≤2*l by omega] at w ⊢
    linarith only [w]
  have v1:=Nat.mul_le_mul_left ((j+1)*(e-l)) (show 2*j≤2*j+3 by omega)
  have v2:e*e≤(j+1)*(l-j)*(e-l):=by
    zify [show l≤e by omega,show j≤l by omega] at rate v1 ⊢
    linarith only [rate,v1]
  refine ⟨rate,?_,v2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0<e by omega)
  exact v2.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem cap860 (lp:107≤l) (big:8*l<e) (hi:e<12*l) (cc:3*l≤2*c)
    (jt:j≤15) :
    (5*e-25*l)*(e*(2*j-1))+32*(e*l)*l≤32*(c*(e-l))*l := by
  have wid:e*(2*j-1)≤4*l*l:=by
    have p:=Nat.mul_le_mul hi.le (show 2*j-1≤29 by omega)
    nlinarith only [p,Nat.mul_le_mul_right l lp]
  have a:=Nat.mul_le_mul_left (5*e-25*l) wid
  have q:=Nat.mul_le_mul_left l (Nat.mul_le_mul_left (e-l) cc)
  have v:=Nat.mul_le_mul_left (l*l) (show e≤13*l by omega)
  zify [show 25*l≤5*e by omega,show l≤e by omega] at a q ⊢
  linarith only [a,q,v]

theorem bill860 (lp:107≤l) (big:8*l<e) (hi:e<12*l) (ey:e≤y)
    (cc:3*l≤2*c) (tc:t≤c) (hj:9≤j) (jt:j≤15) (price:c*e≤r*l)
    (test:rise l t y j=true) :
    pay700 l e c j ∧ screen705 l e c r j := by
  simp only [rise,decide_eq_true_eq] at test
  obtain ⟨rate,mass,main⟩:=rate860 lp big ey jt test.1
  have major:=test.2.trans (Nat.mul_le_mul (Nat.sub_le_sub_left ey (j*l)) (Nat.sub_le_sub_right tc l))
  have jl:e≤j*l:=by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le,zero_mul] at major
    nlinarith
  have minor:l*l≤(e-l)*(c-l):=by
    have z:=Nat.mul_le_mul (show 2*l≤e-l by omega) (show l≤2*(c-l) by omega)
    nlinarith only [z]
  refine ⟨⟨?_,jl,main,major,minor⟩,?_⟩
  · rwa [show l-(j+1)+1=l-j by omega]
  exact screen760 (by omega) (by omega) (by omega) price (by omega) (by omega) rate (cap860 lp big hi cc jt)
#print axioms bill860
end RectangularH3.Upper.Ridge.Fine
