/-! Small natural-number lemmas for the 25≤a≤47 LINEAR_NEAR slice.
This file uses only the automatically imported Init, no Omega or Mathlib. -/
namespace RectangularH3.PaperOuter44.Core

theorem ceil_lower {n d : Nat} (hd : 0<d) :
    n ≤ ((n+d-1)/d)*d := by
  let k := (n+d-1)/d
  let r := (n+d-1)%d
  have e : n+(d-1)=d*k+r :=
    (Nat.add_sub_assoc hd n).symm.trans (Nat.div_add_mod _ _).symm
  have u : n+(d-1)≤d*k+(d-1) := by
    rw [e]
    exact Nat.add_le_add_left (Nat.le_sub_one_of_lt (Nat.mod_lt _ hd)) _
  rw [Nat.mul_comm]
  exact Nat.le_of_add_le_add_right u

theorem donor_count {a n : Nat} (ha : 25≤a) (h : 6*a≤25*n) : 6≤n := by
  apply Nat.le_of_not_lt
  intro hn
  have n5 : n≤5 := Nat.le_of_lt_succ hn
  have ceiling : 25*n≤125 := Nat.mul_le_mul_left 25 n5
  have floor : 150≤6*a := Nat.mul_le_mul_left 6 ha
  exact (by decide : ¬150≤125) (Nat.le_trans floor (Nat.le_trans h ceiling))

/-- Eligible-axis bound makes the per-edge p=a+17 reservations cheap. -/
theorem reserve {a m : Nat} (ha : a≤47) (hm : 200*a≤m) :
    3*(a*(a+17))≤m := by
  have h : 3*(a+17)≤192 := Nat.mul_le_mul_left 3 (Nat.add_le_add_right ha 17)
  have c : 3*(a+17)≤200 := Nat.le_trans h (by decide)
  calc
    _ = (3*a)*(a+17) := (Nat.mul_assoc 3 a (a+17)).symm
    _ = (a*3)*(a+17) := by rw [Nat.mul_comm 3 a]
    _ = a*(3*(a+17)) := Nat.mul_assoc a 3 (a+17)
    _ ≤ a*200 := Nat.mul_le_mul_left a c
    _ = 200*a := Nat.mul_comm _ _
    _ ≤ m := hm

/-- Given the exact expanded discrepancy inequality, drops the positive
denominator and packages the 29×3 followed by 800 estimate. -/
theorem discrepancy_scale {a e den t z : Nat} (ha : 0<a)
    (hden : 800*a≤den) (ht : t≤29) (hz : z≤3*a) (h : e*den≤a*t*z) :
    800*e≤87*a := by
  have p : t*z≤29*(3*a) := Nat.mul_le_mul ht hz
  have k : a*(800*e)≤a*(87*a) := by
    calc
      _ = (a*800)*e := (Nat.mul_assoc a 800 e).symm
      _ = (800*a)*e := by rw [Nat.mul_comm a 800]
      _ = e*(800*a) := Nat.mul_comm _ _
      _ ≤ e*den := Nat.mul_le_mul_left e hden
      _ ≤ a*t*z := h
      _ = a*(t*z) := Nat.mul_assoc a t z
      _ ≤ a*(29*(3*a)) := Nat.mul_le_mul_left a p
      _ = a*(87*a) := by rw [←Nat.mul_assoc 29 3 a]
  exact Nat.le_of_mul_le_mul_left k ha

/-- Division-free geometric capacity as an exact integer-ceil inequality.
This does not assert a real geometric assignment or rank witness. -/
theorem group_ceil {d ell P : Nat} (hP : ell≤P) (hd : d+4≤ell) :
    (P*(d+1)+ell-1)/ell≤P-3 := by
  have d1 : d+1≤ell :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 1≤4) d) hd
  have gap : 3≤ell-(d+1) := (Nat.le_sub_iff_add_le d1).mpr (by
    rw [Nat.add_comm 3 (d+1),Nat.add_assoc]
    exact hd)
  have cap : 3*ell≤P*(ell-(d+1)) := by
    rw [Nat.mul_comm 3 ell]
    exact Nat.mul_le_mul hP gap
  have h₀ : 4≤ell := Nat.le_trans (Nat.le_add_left 4 d) hd
  have h₁ : 3≤P := Nat.le_trans (Nat.le_trans (by decide : 3≤4) h₀) hP
  have h₂ : 0<ell := Nat.lt_of_lt_of_le (by decide : 0<4) h₀
  have sum : P*(d+1)+3*ell≤(P-3)*ell+3*ell := by
    calc
      _ ≤ P*(d+1)+P*(ell-(d+1)) := Nat.add_le_add_left cap _
      _ = P*ell := by
        rw [←Nat.mul_add,Nat.add_comm (d+1),Nat.sub_add_cancel d1]
      _ = _ := by rw [←Nat.add_mul,Nat.sub_add_cancel h₁]
  have good := Nat.le_of_add_le_add_right sum
  exact (Nat.div_le_iff_le_mul h₂).mpr
    (Nat.sub_le_sub_right (Nat.add_le_add_right good ell) 1)

#print axioms ceil_lower
#print axioms donor_count
#print axioms reserve
#print axioms discrepancy_scale
#print axioms group_ceil
end RectangularH3.PaperOuter44.Core
