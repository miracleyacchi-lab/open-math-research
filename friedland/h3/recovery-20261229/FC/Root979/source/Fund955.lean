import Price952
import FC954
namespace RectangularH3.Upper.Ridge.FC
open Move Link Backwards107 Backwards107.YearEnd CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 165000
set_option exponentiation.threshold 32000000
variable {a b c r l x y e j d u z : ℕ}
open FCCheck
private theorem monoAfter {f : ℕ → ℕ} {v w : ℕ}
    (hv:v≤w) (hw:w<b) (h:f (d-1)≤f d) :
    FCCheck.after d v (b-(v+1)) f ≤ FCCheck.after d w (b-(w+1)) f := by
  unfold FCCheck.after
  have q:=Nat.mul_le_mul_left (w-v) h
  zify [hv,show v+1≤b by omega,show w+1≤b by omega] at q ⊢
  linarith

theorem monotoneFeas (hb:0<b) (lo:x≤e) (hi:e≤y)
    (eq:(x+j)/b=(y+j)/b) (ok:feas a b x j=true) :
    Bank29.Feasible a b e j := by
  have eq' : (e+j)/b=(x+j)/b := by
    have u : (x+j)/b≤(e+j)/b := Nat.div_le_div_right (show x+j≤e+j by omega)
    have v : (e+j)/b≤(y+j)/b := Nat.div_le_div_right (show e+j≤y+j by omega)
    omega
  let d:=(x+j)/b+1
  let v:=(x+j)%b
  let w:=(e+j)%b
  have hw:w<b:=Nat.mod_lt _ hb
  have hv:v≤w:=by
    have p:=Nat.div_add_mod (x+j) b
    have q:=Nat.div_add_mod (e+j) b
    rw [eq'] at q
    unfold v w;omega
  have pm : FCCheck.P a j d (d-1)≤FCCheck.P a j d d := by
    have h:=Nat.mul_le_mul_right (d-1) (Nat.sub_le_sub_left (Nat.sub_le d 1) (j+1))
    have dd:=Nat.sub_le d 1; unfold FCCheck.P FCCheck.V;omega
  have um : FCCheck.U a j d (d-1)≤FCCheck.U a j d d := by
    have h:=Nat.mul_le_mul_right (d-1) (Nat.sub_le_sub_left (Nat.sub_le d 1) (j+1))
    unfold FCCheck.U FCCheck.V;omega
  have hm : FCCheck.H a j d (d-1)≤FCCheck.H a j d d := by
    have h:=Nat.mul_le_mul_right (d-1) (Nat.sub_le_sub_left (Nat.sub_le d 1) (j+1))
    unfold FCCheck.H FCCheck.V;omega
  unfold feas at ok
  dsimp only at ok
  obtain ⟨hd,ha,f,g,p,u,vh⟩:=of_decide_eq_true ok
  unfold Bank29.Feasible
  dsimp only
  rw [eq']
  exact ⟨hd,ha,f,fun h=>g (by change 0<b-(w+1) at h;change 0<b-(v+1);omega),
    p.trans (monoAfter hv hw pm),u.trans (monoAfter hv hw um),vh.trans (monoAfter hv hw hm)⟩

theorem fund954 (hb:0<b) (hj:2≤j) (ka:j+1<a) (lo:x≤e) (hi:e≤y)
    (eq:(x+j)/b=(y+j)/b) (ok:fan a b x j=true) :
    ∃ q:Fin b→ℕ,(∑ i,q i)=e+(j+1) ∧ (∀ i,0<q i) ∧ Plan a b j q := by
  let n:=b-1
  let m:=a-(j+1)
  let d:=(x+j)/b+1
  let N:=x+(j+1)-d-n*j
  let z:=N/m
  let D:=(z+1)*m-N
  let p:=(j*j+n-1)/n
  have eq' : (e+j)/b+1=d := by
    have u : (x+j)/b≤(e+j)/b := Nat.div_le_div_right (show x+j≤e+j by omega)
    have v : (e+j)/b≤(y+j)/b := Nat.div_le_div_right (show e+j≤y+j by omega)
    unfold d;omega
  have ez:N≤e+(j+1)-d-n*j:=by unfold N;omega
  unfold fan at ok
  dsimp only at ok
  obtain ⟨up,cost,alt⟩:=of_decide_eq_true ok
  rcases alt with ⟨pj,fit,enough,room⟩|⟨pj,DD,fit,enough,room⟩
  · refine fair792 (e:=e) (j:=j) (p:=p) (d:=d) (H:=n-((d-1)*(j-z)+j))
      (by omega) hb ka pj cost eq' up fit enough ?_
    have zz:z≤(e+(j+1)-d-n*j)/m:=Nat.div_le_div_right ez
    have v:=Nat.mul_le_mul_left (d-1) (Nat.sub_le_sub_left zz j)
    change (d-1)*(j-((e+(j+1)-d-n*j)/m))+j+(n-((d-1)*(j-z)+j))≤n
    change (d-1)*(j-z)+j≤n at room
    omega
  refine boost855 (e:=e) (j:=j) (p:=p) (D:=D) (z:=z+1) (d:=d)
    (H:=n-((d-1)*(j-(z+1))+j)) (by omega) hb ka pj cost eq' up DD fit enough ?_ ?_
  · change (z+1)*m≤e+(j+1)-d-n*j+D
    unfold D;omega
  change (d-1)*(j-(z+1))+j≤n at room
  change (d-1)*(j-(z+1))+j+(n-((d-1)*(j-(z+1))+j))≤n
  omega
#print axioms fund954
#print axioms monotoneFeas
end RectangularH3.Upper.Ridge.FC
