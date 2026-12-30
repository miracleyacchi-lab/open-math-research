import FBWeightedCountQuota

/- Pure scalar positive V24 row construction. The maximal weighted row score
comes from exact equality in the ORIGINAL truncated firstPlan rank allowance.
No search algorithm or additional H3 assumptions. -/
namespace RectangularH3.DotFBWeighted

/-- Literal row charge can be attained with u=W-d*v under these explicit
integer inequalities; includes d=1. -/
theorem row_charge_attained (a m d j q p W v:ℕ) (hd:1≤d)
    (Wexact:W+p+1+(d-1)*(j+1)=a+(d-1)*q)
    (hpv:p+v≤q) (hp:p≤j) (hdv:d*v≤W) (hfit:W≤m+(d-1)*v)
    (hcap:p+W+d≤a+(d-1)*v) (hthreshold:q≤j+1+v) :
    ∃ u:ℕ, u+v≤m ∧ p+v≤q ∧ p≤j ∧ p+u+v+d≤a ∧
      p+u+v+1+(j+1+v-q)*(d-1)=a ∧ u+d*v=W := by
  let u:=W-d*v
  have hu:u+d*v=W:=Nat.sub_add_cancel hdv
  have hv:(d-1)*v+v=d*v := by
    calc
      _=(d-1+1)*v := by rw [Nat.add_mul,Nat.one_mul]
      _=d*v := by rw [Nat.sub_add_cancel hd]
  have hmul : (d-1)*(j+1+v-q)+(d-1)*q=(d-1)*(j+1+v) := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hthreshold]
  refine ⟨u,by omega,hpv,hp,by omega,?_,hu⟩
  rw [Nat.mul_comm (j+1+v-q) (d-1)]
  simp only [Nat.mul_add,Nat.mul_one] at hmul Wexact ⊢
  omega

/-- Exact natural ceiling division by a positive divisor. -/
def rowCeil (n k:ℕ) : ℕ := (n+k-1)/k

theorem rowCeil_spec (n k:ℕ) (hk:0<k) : n≤k*rowCeil n k := by
  have h:=Nat.mod_add_div (n+k-1) k
  have r:=Nat.mod_lt (n+k-1) hk
  unfold rowCeil
  omega

/-- Smallest v meeting the three lower bounds for the maximal row score. -/
def rowMinV (a m d j q p W:ℕ) : ℕ :=
  max (q-j-1) (max (rowCeil (W-m) (d-1)) (rowCeil (p+W+d-a) (d-1)))

/-- d≥2 gives a closed expression for v. Only the two actual upper bounds
and the original p≤j plus the score identity need checking. -/
theorem row_charge_attained_min (a m d j q p W:ℕ) (hd:2≤d)
    (Wexact:W+p+1+(d-1)*(j+1)=a+(d-1)*q)
    (hpv:p+rowMinV a m d j q p W≤q) (hp:p≤j)
    (hdv:d*rowMinV a m d j q p W≤W) :
    let v:=rowMinV a m d j q p W
    ∃ u:ℕ, u+v≤m ∧ p+v≤q ∧ p≤j ∧ p+u+v+d≤a ∧
      p+u+v+1+(j+1+v-q)*(d-1)=a ∧ u+d*v=W := by
  dsimp only
  let v:=rowMinV a m d j q p W
  have hk:0<d-1:=by omega
  have vlo:q-j-1≤v:=le_max_left _ _
  have vfit:rowCeil (W-m) (d-1)≤v:=(le_max_left _ _).trans (le_max_right _ _)
  have vcap:rowCeil (p+W+d-a) (d-1)≤v:=(le_max_right _ _).trans (le_max_right _ _)
  have hf:W-m≤(d-1)*v:=(rowCeil_spec _ _ hk).trans (Nat.mul_le_mul_left _ vfit)
  have hc:p+W+d-a≤(d-1)*v:=(rowCeil_spec _ _ hk).trans (Nat.mul_le_mul_left _ vcap)
  exact row_charge_attained a m d j q p W v (by omega) Wexact hpv hp hdv
    (by omega) (by omega) (by omega)
end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.row_charge_attained
#print axioms RectangularH3.DotFBWeighted.rowCeil_spec
#print axioms RectangularH3.DotFBWeighted.row_charge_attained_min
