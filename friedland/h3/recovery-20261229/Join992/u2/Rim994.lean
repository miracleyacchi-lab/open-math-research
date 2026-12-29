import Init

namespace Rim994
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 80000

variable {a b d e m s r h : Nat}

theorem noDivisor (g : Nat.gcd d e=1) (hs : s=e%d) {k : Nat} (kd:k∣d) (ks:k∣s) : k=1 := by
  have eq := Nat.gcd_rec d e
  rw [← hs] at eq
  exact Nat.dvd_one.mp (by rw [← g,eq];exact Nat.dvd_gcd ks kd)

/-- With a small distance from twice the first dimension, the nonzero
remainder cannot lie above half the period. -/
theorem lower (ha:5≤a) (dd:32≤d) (hb:4*a≤b) (wide:10*d≤b)
    (he:e+2=a+b+d) (eq:s=e%d) (hm:m=e/d) (big:d*d≤e)
    (g:Nat.gcd d e=1) (lo:a-2≤s) (hi:s+(a-2)≤d)
    (dedicated : 0<s → d<b-a+2 → s<m →
      (∃ p, d=s+p*s+1 ∧ (p+2)*m+1≤b) → False)
    (border : 2≤d-s → d<b-a+2 → s<m →
      (∃ k z, s=k*(d-s)+(z+1) ∧ k+(d-s+z)≤m ∧ z+1≤a-3 ∧ (k+2)*m+k+1≤b) → False) :
    2*a≤d+2 ∧ (d+7≤3*a → 2*s+2≤d) := by
  have dm : d≤m := by rw [hm]; exact (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr big
  have me : d*m≤e := by rw [hm];exact Nat.mul_div_le e d
  have me6 : 6*m≤d*m := Nat.mul_le_mul_right m (by omega)
  have neq : 2*s≠d := by
    intro H
    have div : s∣d:=⟨2,by omega⟩
    have z:=noDivisor g eq div (Nat.dvd_refl s)
    omega
  have one : d≠2*s+1 := by
    intro H
    exact dedicated (by omega) (by omega) (by omega) ⟨1,by omega,by omega⟩
  have cost: 3*m+2≤b := by omega
  have small (u:d+7≤3*a) : 2*s+2≤d := by
    apply Classical.byContradiction
    intro n
    have p : d<2*s:=by omega
    exact border (by omega) (by omega) (by omega)
      ⟨1,2*s-d-1,by omega,by omega,by omega,cost⟩
  constructor
  · by_cases j:d+7≤3*a
    · have := small j; omega
    · omega
  · exact small

theorem oddInverse (ha:5≤a) (ad:2*a=d+2) (hs:e%d=a-2) (g:Nat.gcd d e=1) :
    (a-2)*e%d=1 := by
  have ho:a%2=1 := by
    have nd:2∣d:=⟨a-1,by omega⟩
    have eq:=Nat.mod_mod_of_dvd e nd
    rw [hs] at eq
    by_cases z:e%2=0
    · have:=Nat.dvd_one.mp (show 2∣1 by rw [←g];exact Nat.dvd_gcd nd (Nat.dvd_of_mod_eq_zero z))
      omega
    · omega
  have bd:a-2<d:=by omega
  rw [Nat.mul_mod, hs, Nat.mod_eq_of_lt bd]
  let v:=(a-3)/2
  have va:a-2=2*v+1:=by unfold v;omega
  have vd:d=4*v+4:=by omega
  have mul:(a-2)*(a-2)=1+d*v:=by rw [va,vd];grind
  rw [mul,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 1<d)]

/-- The product bound in the extreme residue class has an additional factor two. -/
theorem upper (ha:5≤a) (ad:2*a=d+2) (hs:e%d=a-2)
    (g:Nat.gcd d e=1) (vol:d*r≤e*h)
    (form:r+a*(a-2+d)=(a-1)*e)
    (lt:e<a*(a-2+d)*d) (nd:e%a≠0)
    (unpaid : ∀ p q:Nat, 0<q → p≤b → p*d≤q*e → q*r≤p*h → False)
    (width:e≤2*b) : 2*e≤a*(a-2+d)*d := by
  let K:=a*(a-2+d)
  let q:=a-2
  let p:=q*e/d
  let H:=(a-1)*d-1
  have dp:0<d:=by omega
  have inv:q*e%d=1:=oddInverse ha ad hs g
  have paid:d*p+1=q*e:=by
    have tf:=Nat.mod_add_div (q*e) d
    rw [inv] at tf
    unfold p;omega
  have cost:p≤b:=by
    apply Nat.le_of_mul_le_mul_left _ dp
    have le: q*e≤q*(2*b):=Nat.mul_le_mul_left q width
    have low: q*2≤d:=by unfold q;omega
    rw [←Nat.mul_assoc] at le
    have mul:=Nat.mul_le_mul_right b low; omega
  change r+K=(a-1)*e at form
  change e<K*d at lt
  change 2*e≤K*d
  apply Classical.byContradiction
  intro large
  have hm: H+1=(a-1)*d:=Nat.sub_add_cancel (Nat.mul_pos (by omega) dp)
  have mass:d*r+K*d=e*H+e:=by
    have x:=congrArg (fun y=>d*y) form
    have y:=congrArg (fun z=>e*z) hm
    rw [Nat.mul_add,Nat.mul_comm d K] at x
    rw [Nat.mul_add,Nat.mul_one] at y
    rw [x,y]
    grind
  have hh:H≤h:=by
    by_cases l:h+1≤H
    · have ec:=Nat.mul_le_mul_left e l
      rw [Nat.mul_add,Nat.mul_one] at ec
      omega
    · omega
  have small:K*d-e<d:=by
    apply Classical.byContradiction
    intro n
    have l:H≤q*(K*d-e):=by
      have cap:H≤q*d+d:=by
        rw [show a-1=q+1 by unfold q;omega,Nat.add_mul,Nat.one_mul] at hm
        omega
      have rem:K*d-e≠d:=by
        intro v
        have jd:d∣e:=⟨K-1,by
          have kp:1≤K:=Nat.mul_pos (by omega) (by omega)
          rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm d K];omega⟩
        have := Nat.mod_eq_zero_of_dvd jd;omega
      have low:d+a≤K*d-e:=by
        let M:=e/d
        have ea:e=(a-2)+d*M:=by
          have z:=Nat.mod_add_div e d;rw[hs] at z;exact z.symm
        have km:M+1<K:=by
          by_cases j:K≤M+1
          · have x:=Nat.mul_le_mul_right d j
            rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm M d] at x
            omega
          · omega
        have z:=Nat.mul_le_mul_right d km
        rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm M d] at z
        omega
      have qb:d≤q*a:=by
        have l:=Nat.mul_le_mul_right a (show 2≤q by unfold q;omega);omega
      have z:=Nat.mul_le_mul_left q low
      rw[Nat.mul_add] at z
      omega
    apply unpaid p q (by unfold q;omega) cost (by rw [Nat.mul_comm];omega)
    have z:e*H=d*r+(K*d-e):=by omega
    have eq: d*(p*H)+H=d*(q*r)+q*(K*d-e):=by
      calc
        _=(d*p+1)*H:=by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
        _=q*(e*H):=by rw[paid,Nat.mul_assoc]
        _=_:=by rw[z,Nat.mul_add,Nat.mul_left_comm q d]
    have goal:q*r≤p*H:=Nat.le_of_mul_le_mul_left (by omega) dp
    exact Nat.le_trans goal (Nat.mul_le_mul_left _ hh)
  have z:=Nat.mod_add_div e d
  rw[hs] at z
  have ld : e/d+1=K:=by
    have u:e/d<K:=by
      by_cases j:K≤e/d
      · have x:=Nat.mul_le_mul_right d j
        rw[Nat.mul_comm (e/d) d] at x;omega
      · omega
    by_cases j:e/d+1<K
    · have x:=Nat.mul_le_mul_right d j
      rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm (e/d) d] at x;omega
    · omega
  have total:K*d=e+a:=by
    rw [←ld,Nat.add_mul,Nat.one_mul,Nat.mul_comm (e/d) d];omega
  apply nd
  apply Nat.mod_eq_zero_of_dvd
  exact ⟨(a-2+d)*d-1,by rw[Nat.mul_sub,Nat.mul_one,←Nat.mul_assoc];unfold K at total;omega⟩

#print axioms lower
#print axioms upper
end Rim994
