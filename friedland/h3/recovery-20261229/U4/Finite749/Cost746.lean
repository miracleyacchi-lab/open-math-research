import Plain745
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 140000
variable {a b c e s j l m d N z H r : ℕ}

theorem plainCost746 (hs:1000≤s) (ha:3*s<a) (ab:a≤b) (up:a≤22*s)
    (ll:l+2=a+b) (lo:s*l≤e+60) (sq:b≤5*(s*s))
    (bill:(s+2)*(s+2)≤(b-1)*2) (dl:s+1≤d) (du:d≤s+2)
    (hd:(e+(s+2))/b+1=d) :
    ∃ q:Fin b→ℕ,(∑ i,q i)=e+(s+2+1) ∧ (∀i,0<q i) ∧ Plan a b (s+2) q := by
  have h:(e+(s+2))<(s+2)*b:=(Nat.div_lt_iff_lt_mul (by omega:0<b)).mp (by omega)
  have u:=congrArg (fun t=>s*t) ll
  have w:=Nat.mul_le_mul_left s (show 3*s≤a by omega)
  have y:=Nat.mul_le_mul_left s hs
  have base:1≤b:=by omega
  refine plain745 (by omega) (by omega) ab hd (by omega) du bill ?_ ?_
  · rw [show s+2-2=s by omega]
    zify [base]
    zify at u w y lo hs
    nlinarith only [u,w,y,lo,hs]
  have v:=Nat.mul_le_mul_right (2*s+5) up
  have x:=Nat.mul_le_mul_left b (show 3*s≤a by omega)
  have z:=Nat.mul_le_mul_left (s*s) hs
  have p:e≤b*(s+2):=by rw [Nat.mul_comm];omega
  have f:=Nat.mul_le_mul_left (s+2) lo
  have g:=congrArg (fun t=>(s+2)*t) u
  zify [base,p,show s+2+1≤a by omega]
  zify at f g sq v x y z hs
  nlinarith only [f,g,sq,v,x,y,z,hs]

def Choice746 (s l b e j : ℕ) : Prop :=
  (j=s+2 ∧ (13*(s*s)≤10*b ∨ 100*e≤100*(s*l)+77*b)) ∨
  (j=s+3 ∧ 10*b≤13*(s*s) ∧ 100*(s*l)+77*b≤100*e)

theorem moveCost746 (hs:1000≤s) (_ha:3*s<a) (up:a≤22*s)
    (ll:l+2=a+b) (lo:s*l≤e+60) (sq:20*b≤81*(s*s)) (dh:d≤s+24)
    (choice:Choice746 s l b e j) (hm:m+(j+1)=a)
    (n: e+(j+1)≤N+d+(b-1)*j) (z0:N<m*(z+1)) (bp:1≤b) :
    5*(m*(j-z))≤9*b := by
  by_cases jz:j≤z
  · rw [Nat.sub_eq_zero_of_le jz];simp
  have h:=Nat.mul_le_mul_left s hs
  have u:=congrArg (fun t=>s*t) ll
  have v:=congrArg (fun t=>t*(j+1)) hm
  have goal:5*(m*(j+1))≤9*b+5*N:=by
    rcases choice with ⟨rfl,_⟩|⟨rfl,cut,fee⟩
    · zify [bp] at n
      zify at h u v up lo sq dh hs ⊢
      nlinarith only [n,h,u,v,up,lo,sq,dh,hs]
    · zify [bp] at n
      zify at h u v up cut fee dh hs ⊢
      nlinarith only [n,h,u,v,up,cut,fee,dh,hs]
  rw [Nat.mul_sub]
  rw [Nat.mul_add,Nat.mul_one] at z0 goal
  omega

theorem move746 (hs:1000≤s) (ha:3*s<a) (up:a≤22*s) (ab:a≤b)
    (ll:l+2=a+b) (lo:s*l≤e+60) (sq:20*b≤81*(s*s)) (large:100*s≤b)
    (choice:Choice746 s l b e j) (bill:j*j≤(b-1)*2)
    (hd:(e+j)/b+1=d) (dl:j+1≤d) (dh:d≤s+24) :
    ∃ q:Fin b→ℕ,(∑ i,q i)=e+(j+1) ∧ (∀i,0<q i) ∧ Plan a b j q := by
  have hj:j=s+2 ∨ j=s+3:=choice.imp And.left And.left
  let m:=a-(j+1)
  let n:=b-1
  let H:=n/32
  let N:=e+(j+1)-d-n*j
  let z:=N/m
  have hm:m+(j+1)=a:=by unfold m;omega
  have mp:0<m:=by omega
  have nb:n+1=b:=by unfold n;omega
  have hv:32*H≤n ∧ n≤33*H:=by unfold H;omega
  have z0:N<m*(z+1):=by
    rw [Nat.mul_comm];exact (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self _)
  have pay:=moveCost746 (m:=m) hs ha up ll lo sq dh choice hm
    (N:=N) (by unfold N n;omega) z0 (by omega)
  have small:250*(d*(j-z))≤234*b:=by
    apply Nat.le_of_mul_le_mul_right _ mp
    have v:=Nat.mul_le_mul_right (j-z) (show 50*d≤26*m by omega)
    nlinarith only [Nat.mul_le_mul_left m v,Nat.mul_le_mul_left m pay]
  refine flat732 (H:=H) (by omega) (by omega) (by omega) (by omega) bill hd dl (by omega) ?_ ?_
  · have x:=Nat.mul_le_mul hv.2 (show d-(j+1)+2≤23 by omega)
    have y:=Nat.mul_le_mul_right H (show d-j+(d-(j+1)+2)-1≤45 by omega)
    have w:=Nat.mul_lt_mul_of_pos_right (show 804<m by omega) (show 0<H by omega)
    change n*(d-(j+1)+2)+(d-j+(d-(j+1)+2)-1)*H<m*H
    omega
  change d*(j-z)+j+H≤n
  omega
#print axioms plainCost746
#print axioms move746
end RectangularH3.Upper.Ridge
