import Fair792
import Window793
namespace RectangularH3.Upper.Ridge.Fine
open Move
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 160000
variable {j a A b B x y l e h d F H m v p u T W : ℕ}

open Windows
theorem full795 (hj:10≤j) (ha:3*(j-2)<a) (xa:a≤x) (ax:x≤A) (xy:x≤y) (yb:b≤y)
    (by':y≤B) (bp:2≤b) (eq:e+h=j*l) (ll:l+2=x+y) (fh:F≤h) (hh:h≤H)
    (hd:(e+j)/y+1=d) (dj:j+1≤d) (ok:full793 A b B j (a-(j+1)) F H) :
    ∃ q:Fin y→ℕ,(∑ i,q i)=e+(j+1) ∧ (∀i,0<q i) ∧ Plan x y j q := by
  let n:=b-1
  let m:=a-(j+1)
  let v:=((A-2)*j+j-F)/b+1
  let p:=(j*j+n-1)/n
  let u:=v-1+p
  let W:=((B-1)*(v-1)+j*j+m-1)/m
  let R:=min j ((H+v+m-(2+j*j))/m)
  have ma:m+(j+1)=a:=by unfold m;omega
  have nb:n+1=b:=by unfold n;omega
  have bound:=height766 hj ha xa ax yb (by omega) eq ll fh hd dj
  have dv:d≤j+v:=bound.2
  have z:v+u≤m ∧ p≤j ∧ (j+v-1)*R+j+W≤n:=by
    simp only [full793,Bool.or_eq_true,decide_eq_true_eq] at ok
    exact ok.resolve_left (not_lt.mpr bound.1)
  obtain ⟨fit,pj,pay⟩:=z
  have cost:j*j≤(y-1)*p:=by
    have h:j*j+n-1<(p+1)*n:=(Nat.div_lt_iff_lt_mul (by omega:0<n)).mp (by unfold p;omega)
    rw [Nat.add_mul,one_mul,Nat.mul_comm p] at h
    exact le_trans (by omega : j*j≤n*p) (Nat.mul_le_mul_right p (by omega))
  refine fair792 (H:=W) (by omega) (by omega) (by omega) pj cost hd dj (by unfold u at fit;omega) ?_ ?_
  · have mp:0<m:=by omega
    have h:(B-1)*(v-1)+j*j+m-1<(W+1)*m:=(Nat.div_lt_iff_lt_mul mp).mp
      (by unfold W;exact Nat.lt_succ_self _)
    rw [Nat.add_mul,one_mul,Nat.mul_comm W] at h
    have z:=Nat.mul_le_mul (show y-1≤B-1 by omega) (show d-(j+1)≤v-1 by omega)
    have room:=Nat.mul_le_mul_right W (show m≤x-(j+1) by omega)
    omega
  have km:=Nat.mul_le_mul (Nat.sub_le_sub_right dv 1) (row766 hj ha xa xy eq ll hh ma dv)
  exact le_trans (Nat.add_le_add (Nat.add_le_add km (le_refl j)) (le_refl W)) (pay.trans (by omega))
#print axioms full795
end RectangularH3.Upper.Ridge.Fine
