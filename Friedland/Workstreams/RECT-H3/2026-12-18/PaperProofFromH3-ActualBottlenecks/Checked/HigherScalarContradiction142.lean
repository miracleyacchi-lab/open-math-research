import ProjectiveDescendedContact142
import Mathlib.Tactic.Linarith

/-! Scalar terminal for the PROJECTIVE_COVER boxes. The large-branch
penalty is bounded using an arbitrary rational square-root lower bound;
no real differentiation or computable square root is needed. -/
namespace RectangularH3.Projective

noncomputable section

def higherScalarF142 (u U x y : ℝ) : ℝ :=
  (1+y)^2/y + (u-y)*(y-1/U)/((1-x)*y)

private theorem higher_Fu142 (u U x : ℝ) (hu : 0<u) :
    higherScalarF142 u U x u = u+2+1/u := by
  unfold higherScalarF142
  rw [sub_self,zero_mul,zero_div,add_zero]
  field_simp
  ring

theorem higher_small_contact_box142 (u U x y : ℝ)
    (hU : 0<U) (hUU : U<u) (hx : 0<x) (hx1 : x<1)
    (hy : 0<y) (hyu : y<u) (hcut : (u-y)/(1-x)≤U) :
    higherScalarF142 u U x y ≤ u+2+max U (1/u) := by
  have hu : 0<u := hU.trans hUU
  have h1 : 0<1-x := sub_pos.mpr hx1
  have he : higherScalarF142 u U x y=(1+y)^2/y+((u-y)/(1-x))*((y-1/U)/y) := by
    unfold higherScalarF142
    field_simp
  rw [he]
  by_cases hSign : 0≤y-1/U
  · have hM := mul_le_mul_of_nonneg_right hcut (div_nonneg hSign hy.le)
    calc
      _ ≤ (1+y)^2/y+U*((y-1/U)/y) := by linarith only [hM]
      _ = 2+y+U := by field_simp; ring
      _ ≤ u+2+max U (1/u) := by linarith [le_max_left U (1/u)]
  · have hM : u-y ≤ (u-y)/(1-x) := by
      apply (le_div_iff₀ h1).mpr
      nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hyu.le)]
    have hN := mul_le_mul_of_nonpos_right hM (div_nonpos_of_nonpos_of_nonneg (not_le.mp hSign).le hy.le)
    have hS : (1-u/U)≤0 := by
      rw [sub_nonpos]
      exact (le_div_iff₀ hU).mpr (by simpa using hUU.le)
    have hInv : 1/u≤1/y := one_div_le_one_div_of_le hy hyu.le
    have hm := mul_le_mul_of_nonpos_left hInv hS
    calc
      _ ≤ (1+y)^2/y+(u-y)*((y-1/U)/y) := by linarith only [hN]
      _ = u+2+1/U+(1-u/U)*(1/y) := by field_simp; ring
      _ ≤ u+2+1/U+(1-u/U)*(1/u) := by linarith only [hm]
      _ = u+2+1/u := by field_simp; ring
      _ ≤ u+2+max U (1/u) := by linarith [le_max_right U (1/u)]

theorem higher_large_contact_box142 (u U x y ell v : ℝ)
    (hu : 0<u) (hU : 0<U) (hx : 0<x) (hxell : x≤ell) (hell : ell<1)
    (hy : 0<y) (hyu : y<u) (hv : 0≤v)
    (hBound : v^2≤1+(u/U-1)/ell) (hUU : U<u) :
    higherScalarF142 u U x y ≤ u+2+1/u +
      ell/((1-ell)*u)*(max 0 (u-v))^2 := by
  have hell0 : 0<ell := hx.trans_le hxell
  have hx1 : 0<1-x := by linarith
  have hell1 : 0<1-ell := by linarith
  have hUu : 0≤u/U-1 := by
    rw [sub_nonneg]
    exact (le_div_iff₀ hU).mpr (by simpa using hUU.le)
  have hInv : 1/ell≤1/x := one_div_le_one_div_of_le hx hxell
  have hSq : v^2≤1+(u/U-1)/x := by
    rw [div_eq_mul_one_div] at hBound ⊢
    exact hBound.trans (by linarith only [mul_le_mul_of_nonneg_left hInv hUu])
  have hCoeff : 0≤x/((1-x)*u) := div_nonneg hx.le (mul_nonneg hx1.le hu.le)
  have hCoefUpper : x/((1-x)*u)≤ell/((1-ell)*u) := by
    apply (div_le_div_iff₀ (mul_pos hx1 hu) (mul_pos hell1 hu)).mpr
    have h' := mul_le_mul_of_nonneg_right hxell hu.le
    nlinarith
  have hDif : higherScalarF142 u U x y-(u+2+1/u) =
      x/((1-x)*u) * ((u-y)*(u-(1+(u/U-1)/x)/y)) := by
    unfold higherScalarF142
    field_simp
    ring
  have h1 : (u-y)*(u-(1+(u/U-1)/x)/y) ≤ (u-y)*(u-v^2/y) := by
    have h' := div_le_div_of_nonneg_right hSq hy.le
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h' u) (sub_nonneg.mpr hyu.le)
  have h2 : (u-y)*(u-v^2/y) ≤ (max 0 (u-v))^2 := by
    by_cases hvu : u≤v
    · have hprod : u*y≤v^2 := by
        calc
          u*y ≤ u*u := mul_le_mul_of_nonneg_left hyu.le hu.le
          _ ≤ v*v := mul_le_mul hvu hvu hu.le hv
          _ = v^2 := by ring
      have hdiv : u≤v^2/y := (le_div_iff₀ hy).mpr hprod
      have hzero := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyu.le) (sub_nonpos.mpr hdiv)
      exact hzero.trans (sq_nonneg _)
    · have hpos : 0≤u-v := by linarith
      rw [max_eq_right hpos]
      have hsq : 0≤u*(y-v)^2/y := div_nonneg (mul_nonneg hu.le (sq_nonneg _)) hy.le
      have hId : (u-v)^2-(u-y)*(u-v^2/y)=u*(y-v)^2/y := by field_simp; ring
      linarith
  have h := calc
      x/((1-x)*u) * ((u-y)*(u-(1+(u/U-1)/x)/y)) ≤ x/((1-x)*u)*(max 0 (u-v))^2 :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hCoeff
      _ ≤ ell/((1-ell)*u)*(max 0 (u-v))^2 := mul_le_mul_of_nonneg_right hCoefUpper (sq_nonneg _)
  linarith

#print axioms higher_small_contact_box142
#print axioms higher_large_contact_box142
end
end RectangularH3.Projective
