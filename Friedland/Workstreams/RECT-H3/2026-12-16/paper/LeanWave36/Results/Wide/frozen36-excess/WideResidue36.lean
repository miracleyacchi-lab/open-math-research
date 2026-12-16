import WideArm34

/-! Stable small excess p=q+s: q may be much larger than a.
Transpose the last r≤q columns and pay only floor(sr/q) poles. -/
namespace RectangularH3.Wide29.Poles
open Split26
variable {a q s D y r c : ℕ}

theorem excess_residue (hq : 0<q) (ha : s+2≤a) (hr : r≤q)
    (hd : D+(q+s)=a*q) (hy : D*r≤q*y) :
    NatRealized a q r 0 0 y (q+s) := by
  by_cases hz : r=0
  · subst r;exact emptyC ..
  let m := s*r/q
  have hx : m*q≤s*r := Nat.div_mul_le_self _ _
  have hm : m≤s := Nat.le_of_mul_le_mul_right (hx.trans (Nat.mul_le_mul_left _ hr)) hq
  have ht : r+m≤a*r := by
    have h₁ := Nat.mul_le_mul_right r ha
    have h₂ : s≤s*r := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_mul] at h₁
    omega
  have hj : a*r*q = D*r+q*r+s*r := by
    rw [Nat.mul_right_comm,←hd];ring
  have hk : a*r-(r+m)≤y := by
    have h : a*r-(r+y)≤m := by
      apply (Nat.le_div_iff_mul_le hq).mpr
      rw [Nat.sub_mul,hj,Nat.add_mul,Nat.mul_comm r q,Nat.mul_comm y q]
      omega
    omega
  have h₀ : (r+m)*q≤r*(q+s) := by
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm r s];omega
  exact extraY (realized_bc (sparse_pure (by omega) (by omega)
    (Nat.add_sub_of_le ht) h₀)) hk

theorem excess_band (hq : 0<q) (ha : s+2≤a)
    (hd : D+(q+s)=a*q) (hy : D*c≤q*y) :
    NatRealized a q c 0 0 y (q+s) := by
  have H : NatRealized a q q 0 0 D (q+s) :=
    excess_residue hq ha le_rfl hd (Nat.mul_comm D q).le
  have tile (i : ℕ) : NatRealized a q (q*i) 0 0 (D*i) (q+s) := by
    induction i with
    | zero => exact emptyC ..
    | succ i ih =>
      rw [Nat.mul_succ,Nat.mul_succ]
      exact pure_join ih H
  let n := c/q
  let d := c%q
  have he : q*n+d=c := Nat.div_add_mod c q
  have hQ : q*(D*n)+D*d=D*c := by rw [←he,Nat.mul_add];ring
  have hN : D*n≤y :=
    Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans (hQ.le.trans hy)) hq
  have h₀ : D*d≤q*(y-D*n) := by rw [Nat.mul_sub];omega
  have G := excess_residue hq ha (Nat.mod_lt c hq).le hd h₀
  have J := pure_join (tile n) G
  rwa [he,Nat.add_sub_of_le hN] at J

#print axioms excess_residue
#print axioms excess_band
end RectangularH3.Wide29.Poles
