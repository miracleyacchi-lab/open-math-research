import Windows762
import Plain761
namespace RectangularH3.Upper.Ridge.Windows
open Move
set_option Elab.async false
set_option maxHeartbeats 13000000
set_option maxRecDepth 140000
variable {s j a A b B x y l e h d F H m v : ℕ}

theorem row766 (hj:10≤j) (ha:3*(j-2)<a) (xa:a≤x) (xy:x≤y)
    (eq:e+h=j*l) (ll:l+2=x+y) (hh:h≤H)
    (ma:m+(j+1)=a) (dv:d≤j+v) :
    j-((e+(j+1)-d-(y-1)*j)/(x-(j+1)))≤min j ((H+v+m-(2+j*j))/m) := by
  let N:=e+(j+1)-d-(y-1)*j
  let M:=x-(j+1)
  let z:=N/M
  have hm:M+(j+1)=x:=by unfold M;omega
  have hm':0<m:=by omega
  have mp:0<M:=by omega
  change j-z≤_
  refine le_min (Nat.sub_le _ _) ?_
  by_cases w:j≤z
  · rw [Nat.sub_eq_zero_of_le w];exact Nat.zero_le _
  apply (Nat.le_div_iff_mul_le hm').mpr
  have low:N+d+(y-1)*j≥e+(j+1):=by unfold N;omega
  have up:N<M*(z+1):=by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self _)
  have t: M*j+(y-1)*j+j*j=e+h:=by
    rw [←Nat.add_mul,←Nat.add_mul,show M+(y-1)+j=l by omega,Nat.mul_comm]
    exact eq.symm
  have k:=(Nat.mul_le_mul_left (j-(z+1)) (show m≤M by omega))
  have e1:(j-z)*m=(j-(z+1))*m+m:=by
    rw [show j-z=j-(z+1)+1 by omega,Nat.add_mul,one_mul]
  have e2:(j-(z+1))*M+M*(z+1)=M*j:=by
    rw [Nat.mul_comm (j-(z+1)),←Nat.mul_add,Nat.sub_add_cancel (by omega)]
  omega

theorem height766 (hj:10≤j) (ha:3*(j-2)<a) (xa:a≤x) (ax:x≤A)
    (yb:b≤y) (bp:1≤b) (eq:e+h=j*l) (ll:l+2=x+y) (fh:F≤h)
    (hd:(e+j)/y+1=d) (dj:j+1≤d) :
    F≤(A-2)*j+j ∧ d≤j+(((A-2)*j+j-F)/b+1) := by
  have t:y*j+(x-2)*j=e+h:=by rw [←Nat.add_mul,show y+(x-2)=l by omega,Nat.mul_comm];exact eq.symm
  have lo:(d-1)*y≤e+j:=by rw [←hd,Nat.add_sub_cancel];exact Nat.div_mul_le_self _ _
  have a1:=Nat.mul_le_mul_right j (show x-2≤A-2 by omega)
  have l1:=(Nat.mul_le_mul_left (d-1-j) yb)
  have t1:(d-1-j)*y+y*j=(d-1)*y:=by
    rw [Nat.mul_comm y,←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have z:d-1-j≤((A-2)*j+j-F)/b:=(Nat.le_div_iff_mul_le bp).mpr (by omega)
  omega
end RectangularH3.Upper.Ridge.Windows
