import HigherScalarContradiction142

/-! Exact HIGHER rank-contradiction terminal, stated after dividing the
actual geometric rank charge by the positive common factor wL.
The positive defect term is retained in both branches, so equality
in an accepted PROJECTIVE_COVER comparison is sufficient. -/
namespace RectangularH3.Projective
noncomputable section

theorem higher_charge_forces_strict_terminal142
    (ηk u U x y ε : ℝ) (hu : 0<u) (hU : 0<U) (hx : 0<x) (hx1 : x<1)
    (hy : 0<y) (he : 0<ε)
    (h : ηk * (1-x)*y + max 0 (ε+(1+1/U)*(u-y)) ≤
      (1+y)*(1+u-x*(1+y))) :
    (u≤y → ηk < u+2+1/u) ∧ (y<u → ηk < higherScalarF142 u U x y) := by
  have hx' := sub_pos.mpr hx1
  have hXY : 0<(1-x)*y := mul_pos hx' hy
  constructor
  · intro huy
    have hT : (1+y)*(1+u-x*(1+y)) ≤ (1+y)*(1+u)*(1-x) := by
      have hA := mul_le_mul_of_nonneg_left (show 1+u≤1+y by linarith) hx.le
      have hB := mul_le_mul_of_nonneg_left hA (show 0≤1+y by linarith)
      nlinarith
    by_cases heq : y=u
    · subst y
      have hCharge : 0<max 0 (ε+(1+1/U)*(u-u)) := by simpa using lt_of_lt_of_le he (le_max_right 0 ε)
      have hS : ηk*((1-x)*u) < (1+u)*(1+u)*(1-x) := by nlinarith
      have hId : (u+2+1/u)*((1-x)*u)=(1+u)*(1+u)*(1-x) := by
        field_simp
        ring
      rw [← hId] at hS
      exact (mul_lt_mul_iff_left₀ hXY).mp hS
    · have hStrict : u<y := lt_of_le_of_ne huy (Ne.symm heq)
      have hS : ηk*((1-x)*y) ≤ (1+y)*(1+u)*(1-x) := by
        have hZ : 0≤max 0 (ε+(1+1/U)*(u-y)) := le_max_left _ _
        nlinarith
      have hId : ((1+u)*(1+1/y))*((1-x)*y)=(1+y)*(1+u)*(1-x) := by
        field_simp
        ring
      rw [← hId] at hS
      have hR := (mul_le_mul_iff_left₀ hXY).mp hS
      have hInv := one_div_lt_one_div_of_lt hu hStrict
      have hR' := mul_lt_mul_of_pos_left (show 1+1/y < 1+1/u by linarith)
        (show 0<1+u by linarith)
      have hId' : (1+u)*(1+1/u)=u+2+1/u := by field_simp; ring
      exact hR.trans_lt (hR'.trans_eq hId')
  · intro hyu
    have hCharge := le_max_right 0 (ε+(1+1/U)*(u-y))
    have hS : ηk*((1-x)*y) <
        (1+y)*(1+u-x*(1+y))-(1+1/U)*(u-y) := by nlinarith
    have hId : higherScalarF142 u U x y*((1-x)*y) =
        (1+y)*(1+u-x*(1+y))-(1+1/U)*(u-y) := by
      unfold higherScalarF142
      field_simp
      ring
    rw [← hId] at hS
    exact (mul_lt_mul_iff_left₀ hXY).mp hS

theorem higher_projective_small_terminal142
    (k u U x y ε : ℝ) (hU : 0<U) (hUU : U<u) (hx : 0<x) (hx1 : x<1)
    (hy : 0<y) (he : 0<ε)
    (hCharge : k * (1-x)*y + max 0 (ε+(1+1/U)*(u-y)) ≤
      (1+y)*(1+u-x*(1+y)))
    (hCut : (u-y)/(1-x)≤U)
    (hBox : u+2+max U (1/u)≤k) : False := by
  obtain ⟨hl,hr⟩ := higher_charge_forces_strict_terminal142 k u U x y ε
    (hU.trans hUU) hU hx hx1 hy he hCharge
  by_cases huy : u≤y
  · exact not_lt_of_ge ((by linarith [le_max_right U (1/u)] : u+2+1/u≤u+2+max U (1/u)).trans hBox)
      (hl huy)
  · exact not_lt_of_ge ((higher_small_contact_box142 u U x y hU hUU hx hx1 hy
      (lt_of_not_ge huy) hCut).trans hBox) (hr (lt_of_not_ge huy))

theorem higher_projective_large_terminal142
    (ηk u U x y ε ell v : ℝ) (hU : 0<U) (hUU : U<u) (hx : 0<x) (hxell : x≤ell) (hell : ell<1)
    (hy : 0<y) (he : 0<ε)
    (hCharge : ηk * (1-x)*y + max 0 (ε+(1+1/U)*(u-y)) ≤
      (1+y)*(1+u-x*(1+y)))
    (hv : 0≤v) (hBound : v^2≤1+(u/U-1)/ell)
    (hBox : u+2+1/u+ell/((1-ell)*u)*(max 0 (u-v))^2≤ηk) : False := by
  have hu := hU.trans hUU
  have hx1 := hxell.trans_lt hell
  obtain ⟨hl,hr⟩ := higher_charge_forces_strict_terminal142 ηk u U x y ε hu hU hx hx1 hy he hCharge
  by_cases huy : u≤y
  · have hell0 := hx.trans_le hxell
    have hP : 0≤ell/((1-ell)*u)*(max 0 (u-v))^2 :=
      mul_nonneg (div_nonneg hell0.le (mul_nonneg (by linarith) hu.le)) (sq_nonneg _)
    exact not_lt_of_ge (by linarith) (hl huy)
  · exact not_lt_of_ge ((higher_large_contact_box142 u U x y ell v hu hU hx hxell hell hy
      (lt_of_not_ge huy) hv hBound hUU).trans hBox) (hr (lt_of_not_ge huy))

#print axioms higher_projective_small_terminal142
#print axioms higher_projective_large_terminal142
end
end RectangularH3.Projective
