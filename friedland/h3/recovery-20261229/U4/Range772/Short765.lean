import Windows762
import Plain761
namespace RectangularH3.Upper.Ridge.Windows
open Move
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 140000
variable {s j a A b B x y l e h d F H m : ℕ}

def funded (a b e j:ℕ) : Prop :=
  ∃ q:Fin b→ℕ,(∑ i,q i)=e+(j+1) ∧ (∀i,0<q i) ∧ Plan a b j q

theorem side765 (xa:a≤x) (yb:b≤y) (by':y≤B) (bm:1≤b) (ma:m+(j+1)=a)
    (mp:0<m) (du:d≤j) (hd:(e+j)/y+1=d)
    (g:y*j-e≤H) (ok:side b B j m H d) :
    (x-(j+1))*(d*j)+(y-1)*(d+1-j)+(y*j-e)*(d-1)≤(y-1)*(x-(j+1)) := by
  have lo:(d-1)*y≤e+j:=by rw [←hd,Nat.add_sub_cancel];exact Nat.div_mul_le_self _ _
  have hi:e+j<d*y:=(Nat.div_lt_iff_lt_mul (by omega : 0<y)).mp (by omega)
  have v:=Nat.mul_le_mul_right y du
  have rem:j+(j-d)*b<y*j-e:=by
    have k:=Nat.mul_le_mul_left (j-d) yb
    rw [Nat.sub_mul _ _ y] at k;rw [Nat.mul_comm y j]
    omega
  have top:y*j-e≤(j+1-d)*B+j:=by
    have k:=Nat.mul_le_mul_left (j+1-d) by'
    have t:(j+1-d)*y+d*y=(j+1)*y:=by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    rw [Nat.sub_mul,one_mul] at lo
    rw [Nat.add_mul,one_mul] at t
    rw [Nat.mul_comm y j]
    omega
  have z:=(of_decide_eq_true ok).resolve_left (by omega)
  have pay:=Nat.mul_le_mul_right (d-1) (le_min g top)
  have one:d+1-j≤1:=by omega
  have fee:d*j≤b-1:=by
    apply Nat.le_of_mul_le_mul_left _ mp
    rw [Nat.mul_comm m (b-1)]
    omega
  have k:=Nat.mul_le_mul_right (y-1-(b-1)) (show d+1-j≤m by omega)
  have z1:=Nat.mul_le_mul_right (x-(j+1)-m) (show d*j≤y-1 by omega)
  have eq:(y-1-(b-1))+(b-1)=y-1:=by omega
  have eq2:x-(j+1)-m+m=x-(j+1):=by omega
  have k1:=congrArg (fun z=>z*(d+1-j)) eq
  have k2:=congrArg (fun z=>z*m) eq
  have k3:=congrArg (fun z=>z*(d*j)) eq2
  have k4:=congrArg (fun z=>(y-1)*z) eq2
  rw [Nat.add_mul] at k1 k2 k3
  rw [Nat.mul_add] at k4
  rw [Nat.mul_comm (d+1-j),Nat.mul_comm m] at k
  rw [Nat.mul_comm (d*j)] at z1
  omega

theorem short765 (hj:10≤j) (ha:3*(j-2)<a) (xa:a≤x) (xy:x≤y) (yb:b≤y)
    (by':y≤B) (bp:1≤b) (eq:e+h=j*l) (ll:l+2=x+y) (hh:h≤H)
    (hd:(e+j)/y+1=d) (du:d≤j) (ok:short a b B j (a-(j+1)) H) : funded x y e j := by
  let m:=a-(j+1)
  have ma:m+(j+1)=a:=by unfold m;omega
  have mp:0<m:=by omega
  have t:y*j+(x-2)*j=e+h:=by rw [←Nat.add_mul,show y+(x-2)=l by omega,Nat.mul_comm];exact eq.symm
  have v:=Nat.mul_le_mul_left y du
  have hi:e+j<d*y:=(Nat.div_lt_iff_lt_mul (by omega : 0<y)).mp (by omega)
  rw [Nat.mul_comm d y] at hi
  have inj:=Nat.mul_le_mul_right j (show a-2≤x-2 by omega)
  have g:y*j-e≤H-(a-2)*j:=by omega
  unfold short at ok
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨cost,fee⟩,one⟩,two⟩:=ok.resolve_left (by omega)
  have dl:j-1≤d:=by
    have w:(j-2)*y≤e+j:=by rw [Nat.sub_mul,Nat.mul_comm j y];omega
    have u:=(Nat.le_div_iff_mul_le (by omega:0<y)).mpr w
    omega
  refine plain761 hj (by omega) xy hd dl du (by omega) ?_ ?_
  · have h1:1≤y:=by omega
    have line:(y-1)*(j-2)+j+2*y=y*j+2:=by
      zify [h1,show 2≤j by omega];ring
    omega
  have o:side b B j m (H-(a-2)*j) d:=by
    rcases show d=j ∨ d=j-1 by omega with rfl|rfl
    · exact one
    exact two
  exact side765 xa yb by' bp ma mp du hd g o

#print axioms short765
end RectangularH3.Upper.Ridge.Windows
