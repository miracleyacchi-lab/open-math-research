import WideQuarter34

/-! Join an exact marked quarter-density core to an independently
priced sparse residual at the same global mark budget. -/
namespace RectangularH3.Wide29.Q4
open Split26
variable {a b c n p d u R : ℕ}

theorem cap_below (ha : a≤24) (hl : 4*a<2*p) (hu : p+12<4*a)
    (hv : 65≤4*n) (hr : p*n≤R) : tailCap a 4 p R<R := by
  have hpn := Nat.mul_le_mul_left p (show 17≤n by omega)
  have hx := Nat.mul_le_mul_left p (show a-2≤22 by omega)
  have hy := Nat.mul_le_mul_left R (show 13≤4*a-p by omega)
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<4*a-p)).mpr
  omega

theorem quarter_tail (ha : 13≤a) (ha' : a≤24)
    (hl : 4*a<2*p) (hu : p+12<4*a) (hp : p%2≠0)
    (hv : 65≤4*n) (hb : b=4*n+d)
    (hc : (4*a-p)*c≤p*(a-2)+4*R)
    (hr : p*n+(a-1)*d≤R+u)
    (hs : u+2≤a) (hprice : price a (tailCap a 4 p R) R u≤d)
    (hmark : p*n≤R) : GridSpan a b c R := by
  have H := quarter_piece ha ha' hl hu hp hv hmark
  have hR := cap_below ha' hl hu hv hmark
  have hU := charge_affordable hR hs hprice
  have hw : c≤tailCap a 4 p R :=
    (Nat.le_div_iff_mul_le (by omega : 0<4*a-p)).mpr (by rwa [Nat.mul_comm])
  have M := quota_block hR hs (Nat.sub_add_cancel hU) (by omega) hprice
  have J := (H.add M (by omega)).close (by omega)
  rw [←hb] at J
  exact grid_of_complex (span_project_last hw (complex_of_grid (grid_of_realized J)))

#print axioms cap_below
#print axioms quarter_tail
end RectangularH3.Wide29.Q4
