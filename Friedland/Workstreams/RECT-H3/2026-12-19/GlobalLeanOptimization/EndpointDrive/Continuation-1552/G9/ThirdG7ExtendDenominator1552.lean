import ThirdG7EffectiveChart1331
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.MvPolynomial.Eval

namespace RectangularH3.ThirdG9
open MvPolynomial
open scoped BigOperators
variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I]
  {m : Nat}

noncomputable def donorPivotUnit (d : MvPolynomial (Fin m) K)
    (a : I → MvPolynomial (Fin m) K) (i : I) :
      (Localization.Away (d * a i))ˣ :=
  (IsLocalization.Away.isUnit_of_dvd (d * a i) (dvd_mul_left (a i) d)).unit

/-- In the actual varying chart, adjoining the selected nonzero coefficient
to the old denominator introduces no new free coordinate. -/
noncomputable def donorPivotLocalizedFill (d : MvPolynomial (Fin m) K)
    (a : I → MvPolynomial (Fin m) K) (i : I)
    (z : {j // j ≠ i} → MvPolynomial (Fin m) K) :
      I → Localization.Away (d * a i) :=
  fun j => if h : j = i then
      (↑((donorPivotUnit d a i)⁻¹) : Localization.Away (d * a i)) *
      (algebraMap _ _ (-(∑ b, a b.val * z b)))
    else algebraMap _ _ (z ⟨j,h⟩)

theorem donor_pivot_localized_readback (d : MvPolynomial (Fin m) K)
    (a : I → MvPolynomial (Fin m) K) (i : I)
    (z : {j // j ≠ i} → MvPolynomial (Fin m) K) (t : Fin m → K)
    (hdom : eval t (d * a i) ≠ 0) :
    (fun j =>
      IsLocalization.Away.liftAlgHom (S := Localization.Away (d * a i)) (d * a i)
        (f := aeval t) (isUnit_iff_ne_zero.mpr hdom) (donorPivotLocalizedFill d a i z j)) =
    g7OnePivot (fun j => eval t (a j)) i (fun b => eval t (z b)) := by
  let s : Localization.Away (d*a i) →ₐ[K] K :=
    IsLocalization.Away.liftAlgHom (d*a i) (f := aeval t) (isUnit_iff_ne_zero.mpr hdom)
  have hs (p : MvPolynomial (Fin m) K) :
      s (algebraMap _ _ p) = eval t p :=
    IsLocalization.Away.lift_eq (d * a i) (isUnit_iff_ne_zero.mpr hdom) p
  have hi : eval t (a i) ≠ 0 := by
    intro h
    exact hdom (by rw [map_mul,h,mul_zero])
  have hu : (↑(donorPivotUnit d a i) : Localization.Away (d*a i)) = algebraMap _ _ (a i) :=
    IsUnit.unit_spec _
  have hinv : s (↑((donorPivotUnit d a i)⁻¹) : Localization.Away (d*a i)) =
      (eval t (a i))⁻¹ := by
    apply (mul_eq_one_iff_eq_inv₀ hi).1
    rw [← hs (a i), ← map_mul, ← hu, Units.inv_mul, map_one]
  funext j
  change s (donorPivotLocalizedFill d a i z j) =
    g7OnePivot (fun b => eval t (a b)) i (fun b => eval t (z b)) j
  by_cases hj : j = i
  · subst j
    simp only [donorPivotLocalizedFill,g7OnePivot,dite_true,map_mul,hinv,hs,map_neg,map_sum]
    rw [div_eq_mul_inv,mul_comm]
  · simp [donorPivotLocalizedFill,g7OnePivot,hj,hs]

#print axioms donor_pivot_localized_readback
end RectangularH3.ThirdG9
