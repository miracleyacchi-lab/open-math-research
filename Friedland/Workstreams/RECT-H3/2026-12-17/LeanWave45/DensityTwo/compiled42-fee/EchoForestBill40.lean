import WideForestMany39

/-! Charge via the exact next j² multiple; keeping the residue avoids
an unnecessary factor j² in divisible widths. -/
namespace RectangularH3.Wide29.Forest39.Invoice
variable {a j A s R b c n δ d κ : ℕ}
theorem distance (ha : A+j=a) (hr : R+j*s+δ=A*b)
    (hn : j*c+n=R) (hv : δ*c≤n*(b+s)) (defect : j*n+d=A*δ) :
    d*(j*(b+s)+δ)≤a*δ*(j*s+δ) := by
  have g : A*δ*(j*(b+s)+δ)≤j*n*(j*(b+s)+δ)+a*δ*(j*s+δ) := by
    calc
      _ = j*δ*(A*b)+A*δ*(j*s+δ) := by ring
      _ = j*j*(δ*c)+j*n*δ+a*δ*(j*s+δ) := by rw [←hr,←hn,←ha];ring
      _ ≤ j*j*(n*(b+s))+j*n*δ+a*δ*(j*s+δ) :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hv) _) _
      _ = _ := by ring
  rw [←defect,Nat.add_mul] at g
  exact Nat.le_of_add_le_add_left g

theorem congruence (ha : A+j=a) (hr : R+j*s+δ=A*b)
    (hn : j*c+n=R) (hd : δ≤j*b) (defect : j*n+d=A*δ) :
    d+a*(j*b-δ)=j*j*(b+s+c) := by
  apply Nat.add_left_cancel (n:=j*n+a*δ)
  calc
    _ = j*n+d+a*(δ+(j*b-δ)) := by ring
    _ = A*δ+a*(j*b) := by rw [defect,Nat.add_sub_of_le hd]
    _ = A*δ+j*(A*b)+j*j*b := by rw [←ha];ring
    _ = _ := by rw [←hr,←hn,←ha];ring

def toll (a j b δ : ℕ) := j*j-(a*(j*b-δ))%(j*j)

theorem next_bill {x k m : ℕ} (pos : 0<d) (h : d+x=k*m) :
    k-x%k≤d := by
  have t : x<k*m := by omega
  have p : x/k<m := (Nat.div_lt_iff_lt_mul (by
    by_contra hz
    have : k=0 := by omega
    rw [this,Nat.zero_mul] at t
    omega)).mpr (by rwa [Nat.mul_comm])
  have l := Nat.mul_le_mul_left k (show x/k+1≤m from p)
  rw [Nat.mul_succ] at l
  have g := Nat.mod_add_div x k
  omega

theorem charged (ha : A+j=a) (hr : R+j*s+δ=A*b) (hn : j*c+n=R)
    (hv : δ*c≤n*(b+s)) (hd : δ≤j*b)
    (wide : a*δ*(j*s+δ)<toll a j b δ*(j*(b+s)+δ)) : A*δ≤j*n := by
  by_contra h
  let d := A*δ-j*n
  have ed : j*n+d=A*δ := by unfold d;omega
  have t : toll a j b δ≤d :=
    next_bill (show 0<d by unfold d;omega) (congruence ha hr hn hd ed)
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_right _ t).trans
    (distance ha hr hn hv ed))) wide

theorem factor (ha : A+j=a) (hr : R+j*s+δ=A*b) (hn : j*c+n=R)
    (hv : δ*c≤n*(b+s)) (hd : δ≤j*b)
    (f : κ∣a) (g : κ∣j*j) (wide : a*δ*(j*s+δ)<κ*(j*(b+s)+δ)) : A*δ≤j*n := by
  by_contra h
  let d := A*δ-j*n
  have ed : j*n+d=A*δ := by unfold d;omega
  have e := congruence ha hr hn hd ed
  have dvd : κ∣d := by
    have v : κ∣d+a*(j*b-δ) := by rw [e];exact dvd_mul_of_dvd_left g _
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left f _)).mpr v
  have t : κ≤d := Nat.le_of_dvd (by unfold d;omega) dvd
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_right _ t).trans
    (distance ha hr hn hv ed))) wide

#print axioms charged
#print axioms factor
end RectangularH3.Wide29.Forest39.Invoice
