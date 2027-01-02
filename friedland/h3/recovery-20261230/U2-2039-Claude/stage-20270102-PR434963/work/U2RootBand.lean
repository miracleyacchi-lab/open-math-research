import U2RoomCone
namespace RectangularH3.U2Jan.Room
open CentralRate
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6200000
variable {a b c L t r m D F : ℕ}

/- The lower edge of the interval can be placed at the square-root scale.
   The upper edge uses the lower admissible floor 3D+11. -/
theorem root_bounds (lo : 5≤a) (up : a≤8) (hb : 2001≤b)
    (low : 14*b≤t*t) (high : 5*t+140≤b) (hl : L+2=a+b)
    (rk : r=CertificateScope.rank a b (L+t)) (ms : m=r/a) (dd : D=2*m-b) :
    40≤D ∧ b+D=2*m ∧ 11*D+120≤b ∧ 2*D+6≤t ∧ t<3*(D+2) := by
  have tl : 150≤t := by
    by_contra! nt
    have := Nat.mul_le_mul (show t≤149 by omega) (show t≤149 by omega)
    omega
  have rank : r=(a*b*(L+t)+(2*L+t-1))/(2*L+t) := by
    rw [rk,CertificateScope.rank,show a+b-2=L by omega,show L+(L+t)=2*L+t by omega]
  obtain ⟨hm,dn,du,dt⟩ := removeFloors lo hb hl up (by omega) (by omega) rank ms
  rw [←dd] at dn du dt
  have d0 : t<3*(D+2) := by
    have k := Nat.mul_le_mul_left (D+2) (show 2*L+t≤3*b by omega)
    rw [Nat.mul_left_comm (D+2) 3,Nat.mul_comm (D+2) b] at k
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw [Nat.mul_left_comm b 3]
    omega
  have d1 : 11*D+120≤b := by
    have k := Nat.mul_le_mul_left b (show 11*t+286≤2*L+t by omega)
    have z : (5*(11*D+120))*(2*L+t) ≤ (5*b)*(2*L+t) := by
      rw [Nat.mul_assoc,Nat.mul_assoc 5 b,Nat.add_mul,Nat.mul_assoc 11]
      rw [Nat.mul_add,Nat.mul_left_comm b 11,Nat.mul_comm b 286] at k
      omega
    have hz := Nat.le_of_mul_le_mul_right z (show 0<2*L+t by omega)
    omega
  have d2 : 2*D+6≤t := by
    have k := Nat.mul_le_mul_right t (show 2*b+6+t≤2*L+t by omega)
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2,Nat.mul_comm (2*L+t) t] at k
    have z : (2*D+6)*(2*L+t) ≤ t*(2*L+t) := by
      rw [Nat.add_mul,Nat.mul_assoc 2]
      omega
    exact Nat.le_of_mul_le_mul_right z (by omega)
  exact ⟨by omega,by omega,d1,d2,d0⟩

theorem root_test (lo : 5≤a) (up : a≤8) (hb : 2001≤b)
    (low : 14*b≤t*t) (high : 5*t+140≤b) (hl : L+2=a+b)
    (rk : r=CertificateScope.rank a b (L+t)) (ms : m=r/a) (dd : D=2*m-b)
    (ff : F=3*D+11) : Conditions a b (L+t) t r m D F := by
  obtain ⟨d0,md,d1,d2,d3⟩ := root_bounds lo up hb low high hl rk ms dd
  have w : width b t≤4*m := by unfold width;omega
  have pay : width b t+F*(2*D+2)<m*D := by
    have h := Nat.mul_le_mul_right (D-4) (show 6*D+60≤m by omega)
    have lhs : (6*D+60)*(D-4)+(6*D+60)*4=(6*D+60)*D := by
      rw [←Nat.mul_add,Nat.sub_add_cancel (by omega : 4≤D)]
    have rhs : m*(D-4)+m*4=m*D := by
      rw [←Nat.mul_add,Nat.sub_add_cancel (by omega : 4≤D)]
    rw [ff]
    nlinarith only [w,d0,lhs,rhs,h]
  refine ⟨lo,up,by omega,by omega,ms,md,by omega,by omega,pay,by omega,by omega,
    by omega,by omega,?_⟩
  rw [show F-3*(D+2)=5 by omega]
  omega

theorem root_band (lo : 5≤a) (up : a≤8) (hb : 2001≤b)
    (low : 14*b≤t*t) (high : 5*t+140≤b) :
    GridSpan a b (a+b-2+t) (expected a b (a+b-2+t)) := by
  have h := root_test lo up hb low high (L:=a+b-2) (by omega) rfl rfl rfl rfl
  rw [←rank_eq lo]
  exact grid h (slack lo rfl)
#print axioms root_band
end RectangularH3.U2Jan.Room
