import WideForest39

/-! Actual mixed cells at any positive extra multiplicity up to j.
The pure tail and the two budgets are both retained. -/
namespace RectangularH3.Wide29.Forest39.Many
open Middle34
variable {s j A R n c b δ l h q r m x t : ℕ}

theorem cell (G : Scaled (s+2) q (j*q+m) 1 (q-s))
    (hj : 2≤j) (ht : 2*j<s+2) (hr : R+j*s+δ=(s+2-j)*b)
    (hm : m≤j) (hq : 2≤q) (hw : q≤b+s)
    (hc : δ*q≤m*(b+s)) : Fits (s+2) b R q (j*q+m) := by
  let A := s+2-j
  have ha : A+j=s+2 := Nat.sub_add_cancel (by omega)
  have h₀ := Nat.mul_le_mul_right q hj
  have h₁ := Nat.mul_le_mul_left q (show j+1≤A by omega)
  rw [Nat.mul_add,Nat.mul_one] at h₁
  have h₂ := Nat.le_mul_of_pos_left j (show 0<q by omega)
  have e : q*(s+2)-(j*q+m)=q*A-m := by
    rw [←ha,Nat.mul_add,Nat.mul_comm q j]
    omega
  have price : (q*(s+2)-(j*q+m))*b≤(j*q+m)*(s+2-2)+q*R := by
    rw [e,Nat.sub_mul,Nat.add_sub_cancel,Nat.add_mul]
    rw [Nat.mul_add] at hc
    have y : q*A*b=q*R+j*q*s+δ*q := by
      rw [Nat.mul_assoc,show A*b=R+j*s+δ from hr.symm];ring
    omega
  have X := (G.fill (by omega) (by omega) (by omega) (by omega)
    (by omega) price).2
  rw [Nat.mul_one,Nat.mul_one] at X
  exact fun _ => X

theorem running (hj : 2≤j) (ht : 2*j<s+2) (hr : R+j*s+δ=(s+2-j)*b)
    (hd : 1≤δ) (hl : 2≤l) (hb : (δ+2)*l≤b)
    (hm : m≤j) (hdm : m≤δ) (hz : 1≤m) (lo : x*l≤c) (hi : c≤x*(m*(b+s)/δ))
    (G : ∀ q, l≤q → q≤m*(b+s)/δ → Scaled (s+2) q (j*q+m) 1 (q-s)) :
    Fits (s+2) b R c (j*c+x*m) := by
  have lhs := Nat.mul_le_mul_right l (show δ≤δ+2 by omega)
  have rhs := Nat.le_mul_of_pos_left (b+s) hz
  have lower : l≤m*(b+s)/δ := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_comm]
    omega
  apply Offset.batches _ lower lo hi
  intro q u v
  have e : δ*q≤m*(b+s) := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp v
  have hq := Nat.le_of_mul_le_mul_left (e.trans (Nat.mul_le_mul_right _ hdm)) hd
  exact cell (G q u v) hj ht hr hm (hl.trans u) hq e

theorem distribute (lo : (x+t)*l≤c) (hi : c≤x*h+t*r) (hl : l≤h) (hr : l≤r) :
    ∃ u v : ℕ, x*l≤u ∧ u≤x*h ∧ t*l≤v ∧ v≤t*r ∧ u+v=c := by
  rw [Nat.add_mul] at lo
  have hx := Nat.mul_le_mul_left x hl
  have ht := Nat.mul_le_mul_left t hr
  exact ⟨min (x*h) (c-t*l),c-min (x*h) (c-t*l),by omega,by omega,by omega,by omega,by omega⟩

#print axioms cell
#print axioms running
#print axioms distribute
end RectangularH3.Wide29.Forest39.Many
