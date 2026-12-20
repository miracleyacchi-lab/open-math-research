import FiveCorePhysicalCommonGeneric
import FiveCoreFirstThreePhysical

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix MvPolynomial RectangularH3.Contact

/-- HIGHER/THIRD reserve: if the same first-three row map is onto,
each fixed lower-term contribution can be added. There is ONE nonzero
leading coefficient for every original scalar product. -/
theorem first_three_common_leading_scalar
    {T I J : Type*} [Fintype T] [Fintype I] [Fintype J]
    (F : Matrix I J ℂ) (A : T → Matrix I J ℂ)
    (hF : Function.Surjective F.mulVec) :
    ∃ scale : ℂ, scale ≠ 0 ∧ ∀ t, Function.Surjective (scale • F + A t).mulVec := by
  let D (t : T) : Matrix I J (MvPolynomial Unit ℂ) :=
    F.map (MvPolynomial.C : ℂ →+* MvPolynomial Unit ℂ) +
      (MvPolynomial.X () : MvPolynomial Unit ℂ) • (A t).map (MvPolynomial.C : ℂ →+* MvPolynomial Unit ℂ)
  have he (z : Unit → ℂ) (t : T) : (D t).map (eval z) = F + z () • A t := by
    apply Matrix.ext
    intro i j
    change eval z (MvPolynomial.C (F i j) +
      MvPolynomial.X () * MvPolynomial.C (A t i j)) = F i j + z () * A t i j
    simp
  have hgood (t : T) : Generic (fun z => Function.Surjective ((D t).map (eval z)).mulVec) := by
    apply generic_surjective
    refine ⟨fun _ => 0,?_⟩
    rw [he,zero_smul,add_zero]
    exact hF
  have hne : Generic (fun z : Unit → ℂ => z () ≠ 0) :=
    ⟨MvPolynomial.X (), MvPolynomial.X_ne_zero _, fun z hz => by simpa only [eval_X] using hz⟩
  have HI : Infinite ℂ := Infinite.of_injective (fun i : ℕ => (i : ℂ)) Nat.cast_injective
  obtain ⟨z,hz,hall⟩ := (hne.and (generic_forall hgood)).nonempty
  refine ⟨(z ())⁻¹,inv_ne_zero hz,?_⟩
  intro t
  have hh := hall t
  rw [he] at hh
  have H : (z ())⁻¹ • (F + z () • A t) = (z ())⁻¹ • F + A t := by
    rw [smul_add,smul_smul,inv_mul_cancel₀ hz,one_smul]
  rw [← H]
  exact physical_onto_smul _ _ (inv_ne_zero hz) hh

#print axioms first_three_common_leading_scalar
end RectangularH3.FiveCorePoles.Cotangent
