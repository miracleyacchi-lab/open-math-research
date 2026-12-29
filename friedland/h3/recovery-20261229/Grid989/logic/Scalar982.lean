import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Tactic.IntervalCases
namespace RectangularH3.Reduction980
set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 140000
variable {a b c r e j d l q : ℕ}

theorem countRoom (hj:5≤j) (hb:3*j*j+5*j≤2*b) : 10*j≤b ∧ j*j+2*j≤b-1 := by
  have h:=Nat.mul_le_mul_right j hj
  have t:3*(j*j)+5*j≤2*b:=by simpa [Nat.mul_assoc] using hb
  omega

theorem countPay (hj:5≤j) (hb:3*j*j+5*j≤2*b) (ha:j+2≤a) (y:2≤d) (z:d≤4)
    (cost:2*((d-1)*b)≤3*(a+b-2)+2*j):
    let u:=(d-1)*j+1
    u≤a ∧ j*j+j*d*(a-(j+1))≤(b-1)*(a-u) := by
  obtain ⟨b0,b1⟩:=countRoom hj hb
  dsimp only
  interval_cases d
  · simp only [Nat.reduceSub,one_mul]
    have t:=Nat.mul_le_mul_right (a-(j+1)) b1
    have v:=Nat.mul_le_mul_left (j*j) (show 1≤a-(j+1) by omega)
    exact ⟨by omega,by nlinarith only [t,v]⟩
  · simp only [Nat.reduceSub] at cost ⊢
    have t:=Nat.mul_le_mul_right (a-(2*j+1)) (show 9*j≤b-1 by omega)
    have v:=Nat.mul_le_mul_left j (show j+3*(a-(j+1))≤9*(a-(2*j+1)) by omega)
    exact ⟨by omega,by nlinarith only [t,v]⟩
  · simp only [Nat.reduceSub] at cost ⊢
    have t:=Nat.mul_le_mul_right (a-(3*j+1)) (show 9*j≤b-1 by omega)
    have v:=Nat.mul_le_mul_left j (show j+4*(a-(j+1))≤9*(a-(3*j+1)) by omega)
    exact ⟨by omega,by nlinarith only [t,v]⟩

theorem rateMany (hj:5≤j) (he:l≤e) (g:l≤(j-2)*(e-l)) (h:2*e≤3*l) :
    3*(e^2)≤(3*j+1)*(e-l)*l := by
  zify [show 2≤j by omega,he] at *
  have p:=mul_nonneg (show 0≤((j:ℤ)-2)*(e-l)-l by omega) (show 0≤3*(l:ℤ)-(e-l) by omega)
  have m:=mul_nonneg (show 0≤(j:ℤ)-5 by omega) (sq_nonneg ((e:ℤ)-l))
  nlinarith only [p,m]

theorem priceMany (hj:5≤j) (hl:0<l) (h:l<e) (g:l≤(j-2)*(e-l))
    (cap:(j+2)*(e+1)≤a*b) (vol:a*b*l<(e+1)*(c+l)) (cost:c*e≤r*l) (eq:r+e=a*b) :
    (j+1)*l≤c ∧ (e+c)*l≤c*e ∧ c+e≤r ∧ e+(j+1+1)≤r := by
  have big:(j+1)*l≤c:=by
    by_contra! w
    have xx:=Nat.mul_le_mul_left (e+1) (show c+l≤(j+2)*l by nlinarith only [w])
    nlinarith only [xx,vol,Nat.mul_le_mul_right l cap]
  have z:(e+c)*l≤c*e:=by
    have w:=Nat.mul_le_mul_right (e-l) big
    have v:=Nat.mul_le_mul_left l g
    zify [show 2≤j by omega,h.le] at v w h ⊢
    nlinarith only [v,w,h]
  have u:c+e≤r := by exact Nat.le_of_mul_le_mul_right (by rw [add_comm];exact z.trans cost) hl
  have t:=Nat.mul_le_mul_right (e+1) hj
  refine ⟨big,z,u,?_⟩
  nlinarith only [t,cap,eq,show 1≤e by omega]

theorem lastMany (hj:5≤j) (hb:3*j*j+5*j≤2*b) (hl:l+2=a+b) (hi:2*e≤3*l)
    (hc:(j+1)*l≤c) (rate:3*(e^2)≤(3*j+1)*(e-l)*l) :
    let W:=j+a-2
    let X:=(j+1)*(l-j-W)
    W+j<l ∧ e^2*(l-W)≤X*(e-l)*l ∧ 2*W*e+X*l≤(e+c)*l := by
  let W:=j+a-2
  let X:=(j+1)*(l-j-W)
  have b0:=(countRoom hj hb).1
  have fit:W+j<l:=by unfold W;omega
  have side:(3*j+1)*(l-W)≤3*X:=by
    unfold X
    rw [show l-W=b-j by unfold W;omega,show l-j-W=b-2*j by unfold W;omega]
    zify [show j≤b by omega,show 2*j≤b by omega] at hb ⊢
    nlinarith only [hb]
  have t:=Nat.mul_le_mul_right (l-W) rate
  have u:=Nat.mul_le_mul_right ((e-l)*l) side
  have hX:X+(j+1)*W≤c:=by
    apply le_trans _ hc
    unfold X
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have v:=Nat.mul_le_mul_right l hX
  have w:=Nat.mul_le_mul_left W hi
  have p:=Nat.mul_le_mul_right (W*l) (show 3≤j+1 by omega)
  change W+j<l ∧ e^2*(l-W)≤X*(e-l)*l ∧ 2*W*e+X*l≤(e+c)*l
  exact ⟨fit,by nlinarith only [t,u],by nlinarith only [v,w,p,Nat.zero_le (e*l)]⟩
#print axioms lastMany
#print axioms countPay
end RectangularH3.Reduction980
