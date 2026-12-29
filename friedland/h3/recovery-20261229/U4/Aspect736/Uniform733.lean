import Flat732
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
variable {a b e s d l m n z N H : ℕ}

/-- The loss from taking the integral minimum column height costs
    at most 4m+3b in the demand estimate. -/
theorem loss733 (hs:8≤s) (ma:m+(s+4)=a) (nb:n+1=b) (ll:l+2=a+b)
    (lo:s*l≤e) (dh:d≤2*(s+1)) (grant:e+(s+4)≤N+d+n*(s+3))
    (round:N<m*(z+1)) :
    m*((s+3)-z)≤4*m+3*b := by
  rcases le_or_gt (s+3) z with t|t
  · rw [Nat.sub_eq_zero_of_le t,Nat.mul_zero];omega
  have x:=congrArg (fun u=>s*u) ll
  have y:=congrArg (fun u=>s*u) ma
  have v:=congrArg (fun u=>s*u) nb
  rw [Nat.mul_sub]
  have extra : s*s≥8*s:=Nat.mul_le_mul_right _ hs
  have le : m*(s+3)≤m*z+(4*m+3*b):=by
    nlinarith only [hs,ma,nb,x,y,v,lo,dh,grant,round,extra]
  omega

theorem fund733 (hs:8≤s) (base:18*(s+1)≤m) (nb:n+1=b)
    (big:21*(s+1)≤b) (dh:d≤2*(s+1)) (hi:5*H≤n)
    (loss:m*((s+3)-z)≤4*m+3*b) :
    d*((s+3)-z)+(s+3)+H≤n := by
  have p:=Nat.mul_le_mul_left (3*d) loss
  have q:=Nat.mul_le_mul_right (3*(4*m+3*b)) dh
  have v:=Nat.mul_le_mul_right b base
  have u : 3*(d*((s+3)-z)) ≤ 24*(s+1)+b := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<m by omega)
    nlinarith only [p,q,v]
  omega

theorem room733 (hs:8≤s) (base:18*(s+1)≤m) (big:21*(s+1)≤n+1)
    (dl:s+4≤d) (dh:d≤2*(s+1)) (hi:n<5*H+5) :
    n*(d-(s+4)+3)+(d-(s+3)+(d-(s+4)+3)-1)*H<m*H := by
  have a:=Nat.mul_le_mul (show n≤6*H by omega) (show d-(s+4)+3≤s+1 by omega)
  have b:=Nat.mul_le_mul_right H (show d-(s+3)+(d-(s+4)+3)-1≤2*(s+1) by omega)
  have c:=Nat.mul_lt_mul_of_pos_right (show 8*(s+1)<m by omega) (show 0<H by omega)
  nlinarith only [a,b,c]

theorem allot733 (hs:8≤s) (ha:21*(s+1)≤a) (ab:a≤b) (ll:l+2=a+b)
    (lo:s*l≤e) (high:e<(s+1)*l) (price:(s+3)*b≤e+(s+3)) (bill:(s+3)*(s+3)≤3*(b-1)) :
    ∃ q:Fin b→ℕ,(∑ i,q i)=e+(s+3+1) ∧ (∀i,0<q i) ∧ Plan a b (s+3) q := by
  let n:=b-1
  let m:=a-(s+4)
  let d:=(e+(s+3))/b+1
  let N:=e+(s+4)-d-n*(s+3)
  have bo:0<b:=by omega
  have mo:18*(s+1)≤m:=by omega
  have pay:s+4≤d:=by
    have h: s+3≤(e+(s+3))/b := (Nat.le_div_iff_mul_le bo).mpr price
    omega
  have ceil:d≤2*(s+1):=by
    have x: (e+(s+3))/b<2*(s+1):=(Nat.div_lt_iff_lt_mul bo).mpr (by
      have v:=Nat.mul_le_mul_left (s+1) (show l+2≤2*b by omega)
      nlinarith only [v,high,hs])
    omega
  have bound:=loss733 (m:=m) (a:=a) (b:=b) (n:=n) hs (by omega) (by omega) ll lo ceil
    (N:=N) (by unfold N;omega) (z:=N/m)
    (by rw [Nat.mul_comm];exact (Nat.div_lt_iff_lt_mul (by omega : 0<m)).mp (Nat.lt_succ_self _))
  rw [Nat.mul_comm 3] at bill
  refine flat732 (d:=d) (p:=3) (H:=n/5) (by omega) bo (by omega) (by omega) bill rfl pay (by omega) ?_ ?_
  · exact room733 (n:=n) (H:=n/5) hs mo (by omega) pay ceil (by omega)
  exact fund733 (n:=n) (b:=b) (H:=n/5) hs mo (by omega) (by omega) ceil (by omega) bound
#print axioms allot733
end RectangularH3.Upper.Ridge
