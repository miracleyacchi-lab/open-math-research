import Full766
namespace RectangularH3.Upper.Ridge.Windows
open Move
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 160000
variable {j a A b B x y l e h d F H m v p u T W : ℕ}

theorem enough767 (by':y≤B) (mx:m≤x-(j+1)) (dj:j+1≤d) (dv:d≤j+v)
    (fu:u=v-1+p) (ft:T=m+1-(v+u)) (pos:0<T) (ho:W=(B-1)*u/T+1) :
    (y-1)*(d-(j+1)+p)+(d-j+(d-(j+1)+p)-1)*W<(x-(j+1))*W := by
  have cost:(B-1)*u<W*T:=(Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have small:=Nat.mul_le_mul (show y-1≤B-1 by omega) (show d-(j+1)+p≤u by omega)
  have add:=Nat.mul_le_mul_right W (show T+(d-j+(d-(j+1)+p)-1)≤x-(j+1) by omega)
  rw [Nat.add_mul,Nat.mul_comm T] at add
  omega

theorem full767 (hj:10≤j) (ha:3*(j-2)<a) (xa:a≤x) (ax:x≤A) (xy:x≤y) (yb:b≤y)
    (by':y≤B) (bp:2≤b) (eq:e+h=j*l) (ll:l+2=x+y) (fh:F≤h) (hh:h≤H)
    (hd:(e+j)/y+1=d) (dj:j+1≤d) (ok:full A b B j (a-(j+1)) F H) :
    ∃ q:Fin y→ℕ,(∑ i,q i)=e+(j+1) ∧ (∀i,0<q i) ∧ Plan x y j q := by
  let n:=b-1
  let m:=a-(j+1)
  let v:=((A-2)*j+j-F)/b+1
  let p:=(j*j+n-1)/n
  let u:=v-1+p
  let T:=m+1-(v+u)
  let W:=(B-1)*u/T+1
  let R:=min j ((H+v+m-(2+j*j))/m)
  have ma:m+(j+1)=a:=by unfold m;omega
  have nb:n+1=b:=by unfold n;omega
  have bound:=height766 hj ha xa ax yb (by omega) eq ll fh hd dj
  have dv:d≤j+v:=bound.2
  have z:0<T ∧ j+v<m+(j+1) ∧ p≤j ∧ (j+v)*R+j+W≤n:=by
    simp only [full,Bool.or_eq_true,decide_eq_true_eq] at ok
    exact ok.resolve_left (not_lt.mpr bound.1)
  obtain ⟨pos,fit,pj,pay⟩:=z
  have cost:j*j≤(y-1)*p:=by
    have h:j*j+n-1<(p+1)*n:=(Nat.div_lt_iff_lt_mul (by omega:0<n)).mp (by unfold p;omega)
    rw [Nat.add_mul,one_mul,Nat.mul_comm p] at h
    exact le_trans (by omega : j*j≤n*p) (Nat.mul_le_mul_right p (by omega))
  refine flat732 (H:=W) (by omega) (by omega) (by omega) pj cost hd dj (by omega)
    (enough767 by' (show m≤x-(j+1) by omega) dj dv rfl rfl pos rfl) ?_
  have km:=Nat.mul_le_mul dv (row766 hj ha xa xy eq ll hh ma dv)
  exact le_trans (Nat.add_le_add (Nat.add_le_add km (le_refl j)) (le_refl W)) (pay.trans (by omega))
#print axioms full767
end RectangularH3.Upper.Ridge.Windows
