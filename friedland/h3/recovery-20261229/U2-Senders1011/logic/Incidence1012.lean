import Init

/- Pure dimension estimates. This file does not assume or assert the geometric
   theorem in Incidence.ja.md. The second part uses a numerical upper bound
   on the incidence dimension, with projectivization on each factor. -/
namespace U2Bounds
set_option Elab.async false
set_option maxHeartbeats 2000000
variable {a b d e m s t u n k j w r f h : Nat}

/-- Joint independence remains available after trading one retained
    sender position for each extra direction in the receiver blocks. -/
theorem toll1012 (up:2≤u) (dp:2≤d) (dm:k+n≤m)
    (pay:j*u≤n) :
    (k+(n-j*u))*d+j*(d+u)≤m*d+s := by
  have q:=Nat.mul_le_mul_left j up
  have diff:=Nat.mul_le_mul_left (j*u-j) dp
  have w:=Nat.mul_le_mul_right d (show k+(n-j*u)+j+(j*u-j)≤m by omega)
  rw [Nat.add_mul,Nat.add_mul] at w
  rw [Nat.mul_add]
  omega

/-- If all marked shared positions can be dropped, the private inputs
    alone can still be kept until the receiver spaces suffice by themselves. -/
theorem private1012 (up:2≤u) (tp:2≤t) (dt:d=s+t) (sm:s<m)
    (sk:s=k*t+r) (rp:1≤r) (nk:n+1=t+r)
    (pay:n<j*u) (need:j*u<d-1) :
    k*d+j*(d+u)≤m*d+s := by
  have q:=Nat.mul_le_mul_left j up
  have kp:1≤k:=by
    apply Classical.byContradiction
    intro h
    have :k=0:=by omega
    rw [this,Nat.zero_mul] at sk
    omega
  have c:=Nat.mul_le_mul_left (k-1) tp
  rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul] at c
  have v:=Nat.mul_le_mul_right t kp
  rw [Nat.one_mul] at v
  have cut:k+j+1≤m:=by omega
  have z:=Nat.mul_le_mul_right d cut
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at z
  rw [Nat.mul_add]
  omega

theorem account1012 (up:2≤u) (tp:2≤t) (dt:d=s+t) (sm:s<m)
    (sk:s=k*t+r) (rp:1≤r) (nk:n+1=t+r) (fits:k+n≤m)
    (need:j*u<d-1) :
    ∃h:Nat,h≤n ∧ (k+h)*d+j*(d+u)≤m*d+s ∧ j*d+(d-1)≤j*(d+u)+k*t+h := by
  by_cases pay:j*u≤n
  · refine ⟨n-j*u,by omega,toll1012 up (by omega) fits pay,?_⟩
    rw [Nat.mul_add]
    omega
  exact ⟨0,by omega,private1012 up tp dt sm sk rp nk (by omega) need,
    by rw [Nat.mul_add];omega⟩

/-- Number of remaining degrees of freedom in a common nonzero relation
    and a projective functional, versus the independent scalar equations. -/
theorem strict1012 (e0:e=m*d+s) (split:s=w+r) (n0:n+1=t+r)
    (bound:j*d+w+n≤f) (sub:j≤m) (proper:f<e) (tp:1≤t) :
    (t-1)+(e-f-1)<(m-j)*d := by
  rw [Nat.sub_mul]
  have q:=Nat.mul_le_mul_right d sub
  omega

theorem square1012 (ha:5≤a) (ab:4*a≤b) (hb:150≤b) (hd:6≤d)
    (he:e+2=a+b+d) (ee:d*d≤e) (ms:e=m*d+s) (sm:s<d) :
    d≤m ∧ d-1≤m ∧ s<m ∧ d<b-a+2 ∧ 2*m+1≤b := by
  have q:=Nat.mul_le_mul_right d hd
  have v:=Nat.mul_le_mul_left m hd
  have dm:d≤m:=by
    apply Classical.byContradiction
    intro h
    have z:=Nat.mul_le_mul_right d (show m+1≤d by omega)
    rw [Nat.add_mul, Nat.one_mul] at z
    omega
  omega

#print axioms account1012
#print axioms strict1012
#print axioms square1012
end U2Bounds
