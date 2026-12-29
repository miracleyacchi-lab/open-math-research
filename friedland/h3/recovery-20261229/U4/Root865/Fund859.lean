import Boost855
import Pilot857
import Root856
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange Mini.Flight
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 158000
variable {a b j e x y l c : ℕ}

theorem funded859 (ha:48≤a) (hb:48≤b) (hj:9≤j) (jt:j≤15)
    (le:x≤e) (ge:e≤y) (t:fund a b j x y=true) : Windows.funded a b e j := by
  let n:=b-1
  let m:=a-(j+1)
  let d:=(y+j)/b+1
  let u:=(e+j)/b+1
  let N:=x+(j+1)-d-n*j
  let z:=N/m
  let D:=(z+1)*m-N
  let p:=(j*j+n-1)/n
  let v:=n*(d-(j+1))+j*j
  simp only [fund,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at t
  change (j*b≤x+j ∧ j*j≤n*p) ∧
    (p≤j ∧ d-j+(d-(j+1)+p)≤m ∧ v≤m*(n-((d-1)*(j-z)+j)) ∧ (d-1)*(j-z)+j≤n ∨
     p+1≤j ∧ D≤n ∧ d-j+1+(d-(j+1)+p+(d-1))≤m ∧
           v+(d-1)*D≤m*(n-((d-1)*(j-(z+1))+j)) ∧ (d-1)*(j-(z+1))+j≤n) at t
  obtain ⟨⟨bx,cost⟩,q⟩:=t
  have uj:j+1≤u:=Nat.succ_le_succ ((Nat.le_div_iff_mul_le (by omega:0<b)).mpr (by omega))
  have ud:u≤d:=Nat.succ_le_succ (Nat.div_le_div_right (by omega))
  have ez:N≤e+(j+1)-u-n*j:=by unfold N;omega
  have bill:n*(u-(j+1))+j*j≤v:=Nat.add_le_add (Nat.mul_le_mul_left n (Nat.sub_le_sub_right ud _)) le_rfl
  have ka:j+1<a:=by omega
  rcases q with ⟨pj,fit,enough,paid⟩|⟨pj,DD,fit,enough,paid⟩
  · refine fair792 (e:=e) (j:=j) (p:=p) (H:=n-((d-1)*(j-z)+j)) (d:=u) (by omega) (by omega)
      ka pj cost rfl uj (by change u-j+(u-(j+1)+p)≤m;omega) (bill.trans enough) ?_
    have up:z≤(e+(j+1)-u-n*j)/m:=Nat.div_le_div_right ez
    have vp:=Nat.mul_le_mul (Nat.sub_le_sub_right ud 1) (Nat.sub_le_sub_left up j)
    change (u-1)*(j-((e+(j+1)-u-n*j)/m))+j+(n-((d-1)*(j-z)+j))≤n
    omega
  have extra:=Nat.mul_le_mul_right D (Nat.sub_le_sub_right ud 1)
  refine boost855 (e:=e) (j:=j) (p:=p) (D:=D) (z:=z+1) (d:=u)
    (H:=n-((d-1)*(j-(z+1))+j)) (by omega) (by omega) ka pj cost rfl uj DD
    (by change u-j+1+(u-(j+1)+p+(u-1))≤m;omega) ((Nat.add_le_add bill extra).trans enough) ?_ ?_
  · change (z+1)*m≤e+(j+1)-u-n*j+D
    unfold D;omega
  have vp:=Nat.mul_le_mul_right (j-(z+1)) (Nat.sub_le_sub_right ud 1)
  change (u-1)*(j-(z+1))+j+(n-((d-1)*(j-(z+1))+j))≤n
  omega
#print axioms funded859
end RectangularH3.Upper.Ridge.Fine
