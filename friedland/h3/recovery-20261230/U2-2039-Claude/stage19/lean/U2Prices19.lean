namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {a b d e l m j : Nat}

private theorem sideBound {x y : Nat} (jx : x ≤ y*(j+1))
    (z : x*(b-j) ≤ y*((j+1)*(b-2*j))) (pr : y*(e*e) ≤ x*d*l) (yp : 0 < y) :
    (b-j)*(e*e) ≤ (j+1)*(b-2*j)*d*l ∧ e*e ≤ (j+1)*d*l := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ yp
    calc
      _ = (b-j) * (y*(e*e)) := Nat.mul_left_comm _ _ _
      _ ≤ (b-j) * (x*d*l) := Nat.mul_le_mul_left _ pr
      _ = x*(b-j)*(d*l) := by rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm (b-j) x,Nat.mul_assoc (x*(b-j)) d l]
      _ ≤ (y*((j+1)*(b-2*j)))*(d*l) := Nat.mul_le_mul_right _ z
      _ = _ := by simp only [Nat.mul_assoc]
  · apply Nat.le_of_mul_le_mul_left _ yp
    exact Nat.le_trans pr (by
      rw [←Nat.mul_assoc y _ l, ←Nat.mul_assoc y (j+1) d]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ jx))

private theorem fourSide (hb : 501 ≤ b) (jb : 13*j ≤ b) (hj : 20 ≤ j)
    (j2 : j*j+2 ≤ e+j) (hi : 15*e ≤ 32*b)
    (pr : 2*(e*e) ≤ (2*j-3)*d*l) :
    (b-j)*(e*e) ≤ (j+1)*(b-2*j)*d*l ∧ e*e ≤ (j+1)*d*l := by
  apply sideBound (by omega) _ pr (by decide)
  have h : 2*j*j+7*j ≤ 5*b := by rw [Nat.mul_assoc]; omega
  have x := Nat.sub_add_cancel (show 3 ≤ 2*j by omega)
  have y := Nat.sub_add_cancel (show j ≤ b by omega)
  have z := Nat.sub_add_cancel (show 2*j ≤ b by omega)
  have id : (2*j-3)*(b-j)+5*b = 2*((j+1)*(b-2*j))+(2*j*j+7*j) := by
    grind
  omega

private theorem threeSide (hb : 501 ≤ b) (jb : 13*j ≤ b) (hj : 19 ≤ j)
    (j2 : j*j ≤ 2*b+14) (pr : 5*(e*e) ≤ (5*j-7)*d*l) :
    (b-j)*(e*e) ≤ (j+1)*(b-2*j)*d*l ∧ e*e ≤ (j+1)*d*l := by
  apply sideBound (by omega) _ pr (by decide)
  have h : 5*j*j+17*j ≤ 12*b := by rw [Nat.mul_assoc]; omega
  have x := Nat.sub_add_cancel (show 7 ≤ 5*j by omega)
  have y := Nat.sub_add_cancel (show j ≤ b by omega)
  have z := Nat.sub_add_cancel (show 2*j ≤ b by omega)
  have id : (5*j-7)*(b-j)+12*b = 5*((j+1)*(b-2*j))+(5*j*j+17*j) := by
    grind
  omega

private theorem fourRate (eq : e=l+d) (u : e ≤ (m+1)*d) (small : 15*d < l) :
    2*(e*e) ≤ (2*(m+4)-3)*d*l := by
  have a := Nat.mul_le_mul_right l u
  have b := Nat.mul_le_mul_right d (show 2*d ≤ l by omega)
  have sum : e*e = e*l + l*d + d*d := by grind
  have id : (2*(m+4)-3)*d*l = 2*((m+1)*d*l) + 3*(l*d) := by
    rw [show 2*(m+4)-3 = 2*m+5 by omega]
    grind
  rw [Nat.mul_assoc] at b
  omega

private theorem threeRate (eq : e=l+d) (u : 2*e ≤ (2*m+1)*d) (small : 15*d < l) :
    5*(e*e) ≤ (5*(m+3)-7)*d*l := by
  have a := Nat.mul_le_mul_right l u
  have b := Nat.mul_le_mul_right d (show 10*d ≤ l by omega)
  have sum : e*e = e*l + l*d + d*d := by grind
  have id : 2*((5*(m+3)-7)*d*l) = 5*((2*m+1)*d*l) + 11*(l*d) := by
    rw [show 5*(m+3)-7 = 5*m+8 by omega]
    grind
  rw [Nat.mul_assoc] at b
  rw [Nat.mul_assoc 2 e l] at a
  omega

private theorem markWidth (hb : 501 ≤ b) (hi : 15*e ≤ 32*b) (j2 : j*j+2 ≤ e+j) :
    13*j ≤ b := by
  by_cases small : 13*j ≤ b
  · exact small
  have a := Nat.mul_le_mul_right j (show 39 ≤ j by omega)
  omega

/-- Two possible choices of j suffice. In the second case the remainder is
    at most 13, which improves the price bound. -/
theorem chooseMarks (ab : a ≤ b) (big : 2*b < 3*a) (hb : 501 ≤ b)
    (hl : l+2 = a+b) (eq : e=l+d) (dp : 0 < d) (sm : 15*d < l)
    (hm : m=e/d) (gap : m+7 ≤ d) :
    ∃ j, (j=m+4 ∨ j=m+3) ∧ 19 ≤ j ∧ 13*j ≤ b ∧ 8*j ≤ a ∧ j*j+2 ≤ e+j ∧
      (b-j)*(e*e) ≤ (j+1)*(b-2*j)*d*l ∧ e*e ≤ (j+1)*d*l := by
  have lo : 16 ≤ m := by rw [hm]; exact (Nat.le_div_iff_mul_le dp).mpr (by omega)
  have low : m*d ≤ e := by rw [hm]; exact Nat.div_mul_le_self _ _
  have high : e < (m+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (by omega)
  have upper : 15*e ≤ 32*b := by omega
  by_cases fits : (m+4)*(m+4)+2 ≤ e+(m+4)
  · have jb := markWidth hb upper fits
    exact ⟨_,.inl rfl,by omega,jb,by omega,fits,
      fourSide hb jb (by omega) fits upper (fourRate eq (Nat.le_of_lt high) sm)⟩
  have gapMul := Nat.mul_le_mul_left m gap
  have i : m*(m+7) = m*m+7*m := by grind
  have j4 : (m+4)*(m+4) = m*m+8*m+16 := by grind
  have j3 : (m+3)*(m+3) = m*m+6*m+9 := by grind
  have dp26 : 26 ≤ d := by
    by_cases p : d ≤ 25
    · have t : (m+1)*d ≤ 19*25 := Nat.mul_le_mul (by omega) p
      omega
    omega
  have u : 2*e ≤ (2*m+1)*d := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  have save : m*(m+7)+d ≤ m*d+(m+7) := by
    have x := Nat.mul_le_mul_left (m-1) gap
    have y := Nat.sub_add_cancel (show 1 ≤ m by omega)
    have q : m*(m+7) = (m-1)*(m+7) + (m+7) := by grind
    have t : m*d = (m-1)*d+d := by grind
    omega
  have fits3 : (m+3)*(m+3)+2 ≤ e+(m+3) := by omega
  have jb := markWidth hb upper fits3
  exact ⟨_,.inr rfl,by omega,jb,by omega,fits3,
    threeSide hb jb (by omega) (by omega) (threeRate eq u sm)⟩
#print axioms chooseMarks
end RectangularH3.U2Jan
