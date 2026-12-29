import Cost752
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 140000
variable {a b c e s j l m d N z H r : ℕ}

theorem move753 (hs:110≤s) (ha:3*s<a) (up:a≤22*s) (ab:a≤b)
    (ll:l+2=a+b) (lo:s*l≤e+60) (sq:100*b≤438*(s*s)) (large:80*(s+4)≤b)
    (choice:Choice752 s l b e j) (bill:j*j≤(b-1)*2)
    (hd:(e+j)/b+1=d) (dl:j+1≤d) (dh:d≤s+32) (sm:a≤4*s → d≤s+6) (mid:a≤8*s → d≤s+12) :
    ∃ q:Fin b→ℕ,(∑ i,q i)=e+(j+1) ∧ (∀i,0<q i) ∧ Plan a b j q := by
  have hj:j=s+2 ∨ j=s+3:=choice.imp And.left And.left
  let m:=a-(j+1)
  let n:=b-1
  let N:=e+(j+1)-d-n*j
  let z:=N/m
  have hm:m+(j+1)=a:=by unfold m;omega
  have mp:0<m:=by omega
  have nb:n+1=b:=by unfold n;omega
  have z0:N<m*(z+1):=by
    rw [Nat.mul_comm];exact (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self _)
  by_cases short:a≤4*s
  · have w:=sm short
    let H:=n/36
    have hv:36*H≤n ∧ n≤37*H:=by unfold H;omega
    have pay:=local752 (m:=m) hs ha short ll lo sq w choice hm
      (N:=N) (by unfold N n;omega) z0 (by omega)
    have small:20000*(d*(j-z))≤19153*b:=by
      apply Nat.le_of_mul_le_mul_right _ mp
      have v:=Nat.mul_le_mul_right (j-z) (show 200*d≤107*m by omega)
      nlinarith only [Nat.mul_le_mul_left m v,Nat.mul_le_mul_left m pay]
    refine flat732 (H:=H) (by omega) (by omega) (by omega) (by omega) bill hd dl (by omega) ?_ ?_
    · have x:=Nat.mul_le_mul hv.2 (show d-(j+1)+2≤5 by omega)
      have y:=Nat.mul_le_mul_right H (show d-j+(d-(j+1)+2)-1≤8 by omega)
      have w:=Nat.mul_lt_mul_of_pos_right (show 193<m by omega) (show 0<H by omega)
      change n*(d-(j+1)+2)+(d-j+(d-(j+1)+2)-1)*H<m*H
      omega
    change d*(j-z)+j+H≤n
    omega
  let H:=n/20
  have hv:20*H≤n ∧ n≤21*H:=by unfold H;omega
  have pay:=broad752 (m:=m) hs ha up ll lo sq dh choice hm
    (N:=N) (by unfold N n;omega) z0 (by omega)
  have small:5000*(d*(j-z))≤4465*b:=by
    apply Nat.le_of_mul_le_mul_right _ mp
    have v:=Nat.mul_le_mul_right (j-z) (show 50*d≤19*m by omega)
    nlinarith only [Nat.mul_le_mul_left m v,Nat.mul_le_mul_left m pay]
  refine flat732 (H:=H) (by omega) (by omega) (by omega) (by omega) bill hd dl (by omega) ?_ ?_
  · have x:=Nat.mul_le_mul_right (d-(j+1)+2) hv.2
    have w:=Nat.mul_lt_mul_of_pos_right
      (show 21*(d-(j+1)+2)+(d-j+(d-(j+1)+2)-1)<m by omega) (show 0<H by omega)
    change n*(d-(j+1)+2)+(d-j+(d-(j+1)+2)-1)*H<m*H
    nlinarith only [x,w]
  change d*(j-z)+j+H≤n
  omega

#print axioms move753
end RectangularH3.Upper.Ridge
