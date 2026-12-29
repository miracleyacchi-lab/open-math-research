import Init

namespace SmallDiff989
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 90000
variable {a b d e s m : Nat}

/-- Numerical consequences of the four exclusions in U2. -/
theorem narrow (ha : 5 ≤ a) (hb : 4*a ≤ b) (hd : 2 ≤ d)
    (gap : 10*d ≤ b) (big : d*d ≤ e) (he : e+2 = a+b+d)
    (hs : s = e%d) (hm : m = e/d) (pos : 1 < s)
    (large : e < a*(a-2+d)*d)
    (unit : d=s+1 → d < b-a+2 → s<m → 2*m+1≤b → False)
    (border : 2 ≤ d-s → d < b-a+2 → s<m →
      (∃ k z, s=k*(d-s)+(z+1) ∧ k+(d-s+z)≤m ∧ z+1≤a-3 ∧ (k+2)*m+k+1≤b) → False)
    (coprime : 2≤Nat.gcd d e → e≤2*b → s≤(a-3)*m → False) :
    2*a ≤ d+3 ∧ 2*(a-2) ≤ s+(d-s) ∧ a-2 ≤ s ∧ s+(a-2) ≤ d ∧
      b < ((d+3)/2)*((d+3)/2-2+d)*d := by
  have hd0 : 0<d := by omega
  have sd : s<d := by rw [hs];exact Nat.mod_lt e hd0
  have dm : d≤m := by rw [hm];exact (Nat.le_div_iff_mul_le hd0).mpr big
  have me : d*m≤e := by rw [hm];exact Nat.mul_div_le e d
  have me3 : 3*m≤d*m := Nat.mul_le_mul_right _ (by omega)
  have ts : 2≤d-s := by
    apply Classical.byContradiction
    intro short
    exact unit (by omega) (by omega) (by omega) (by omega)
  let t := d-s
  let k := (s-1)/t
  let z := (s-1)%t
  have zt : z<t := Nat.mod_lt _ (by unfold t;omega)
  have ks : s = k*t+(z+1) := by
    have h : z+t*k=s-1 := Nat.mod_add_div _ _
    rw [Nat.mul_comm t] at h
    omega
  have kt : k*2≤k*t := Nat.mul_le_mul_left k ts
  have cost : (k+2)*m+k+1≤b := by
    have t2 : 2*((k+2)*m) ≤ (d+1)*m := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by unfold t at *;omega)
    rw [Nat.add_mul d 1 m,Nat.one_mul] at t2
    unfold t at *
    omega
  have high : a-2≤z+1 := by
    apply Classical.byContradiction
    intro low
    apply border ts (by omega) (by omega)
    exact ⟨k,z,ks,by unfold t at *;omega,by omega,cost⟩
  have aSmall : a-2≤s := by omega
  have at' : a-2≤d-s := by unfold t at zt;omega
  have unequal : s≠d-s := by
    intro h
    have div : s ∣ d := ⟨2,by omega⟩
    have div' : s ∣ e := by
      have u : s+d*(e/d)=e := by rw [hs];exact Nat.mod_add_div _ _
      rw [← u]; exact Nat.dvd_add (Nat.dvd_refl s) ⟨2*(e/d),by rw [←Nat.mul_assoc];exact congrArg (fun x => x*(e/d)) (by omega : d=s*2)⟩
    have p := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left e hd0) (Nat.dvd_gcd div div')
    have pm := Nat.mul_le_mul_right m (show 1≤a-3 by omega)
    rw [Nat.one_mul] at pm
    exact coprime (by omega) (by omega) (by omega)
  have lim : 2*a ≤ d+3 := by omega
  have h1 : a≤(d+3)/2 := by omega
  refine ⟨lim,by omega,aSmall,by omega,?_⟩
  have le := Nat.mul_le_mul_right d (Nat.mul_le_mul h1 (Nat.add_le_add_right (Nat.sub_le_sub_right h1 2) d))
  omega

theorem bounded (h : b < 25000 ∨ 4*a<b) (hd : 2≤d)
    (he : e+2=a+b+d)
    (use : 4*a≤b → 100≤b → 10*d≤b → d*d≤e →
        b < ((d+3)/2)*((d+3)/2-2+d)*d) (small : d≤31) : b < 25000 := by
  apply Classical.byContradiction
  intro high
  have u := Nat.mul_le_mul small small
  have t := use (by omega) (by omega) (by omega) (by omega)
  have v := Nat.mul_le_mul (Nat.mul_le_mul
    (show (d+3)/2≤17 by omega) (show (d+3)/2-2+d≤46 by omega)) small
  omega

#print axioms narrow
#print axioms bounded
end SmallDiff989
