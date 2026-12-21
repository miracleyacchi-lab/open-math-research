import ThirdG7PathDenominator1759
import ThirdG7CentreLift1353

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K : Type*} [Field K] {m : ℕ}
variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq P]

theorem g7_path_eval_extend (d a : MvPolynomial (Fin m) K) (t : Fin m → K)
    (hd : eval t d ≠ 0) (hda : eval t (d*a) ≠ 0) (x : Localization.Away d) :
    g7PathEval (d*a) t hda
      (IsLocalization.Away.awayToAwayRight (S := Localization.Away d)
        (P := Localization.Away (d*a)) d a x) = g7PathEval d t hd x := by
  let G : Localization.Away d →+* Localization.Away (d*a) :=
    IsLocalization.Away.awayToAwayRight d a
  have hf : (g7PathEval (d*a) t hda).toRingHom.comp G = (g7PathEval d t hd).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro z
    change g7PathEval (d*a) t hda (G (algebraMap _ _ z)) =
      g7PathEval d t hd (algebraMap _ _ z)
    rw [show G (algebraMap _ _ z) = algebraMap _ _ z from
      IsLocalization.Away.awayToAwayRight_eq d a z, g7_path_eval_polynomial,
      g7_path_eval_polynomial]
  exact RingHom.congr_fun hf x

omit [Fintype I] in
private theorem g7_specialize_square_inverse {R : Type*} [CommRing R]
    (f : R →+* K) (A : Matrix P P R) (hA : IsUnit A.det) :
    (A⁻¹).map f = (A.map f)⁻¹ := by
  have hD : IsUnit (A.map f).det := by
    change IsUnit (f.mapMatrix A).det
    rw [← f.map_det]
    exact hA.map f
  have h1 : A.map f * (A⁻¹).map f = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hA]
    exact Matrix.map_one f (map_zero f) (map_one f)
  calc
    _ = ((A.map f)⁻¹ * A.map f) * (A⁻¹).map f := by
      rw [Matrix.nonsing_inv_mul _ hD, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

omit [Fintype I] in
/-- At each literal chosen old centre pivot, evaluation of the rational
centre coefficients gives exactly the physical centre-lift coefficients.
The source determinant is inverted in the same accumulated denominator. -/
theorem g7_rational_prefix_lift_readback
    (d : MvPolynomial (Fin m) K) (t : Fin m → K) (hd : eval t d ≠ 0)
    (U : Matrix I P (Localization.Away d)) (p : P → I)
    (hp : IsUnit (U.submatrix p id).det) (x : I → Localization.Away d) :
    (fun i => g7PathEval d t hd (((U.submatrix p id)⁻¹ *ᵥ (x ∘ p)) i)) =
      actualCentreLiftCoords (U.map (g7PathEval d t hd))
        p (fun i => g7PathEval d t hd (x i)) := by
  let f := (g7PathEval d t hd).toRingHom
  change (fun i => f (((U.submatrix p id)⁻¹ *ᵥ (x ∘ p)) i)) =
      ((U.map f).submatrix p id)⁻¹ *ᵥ ((fun i => f (x i)) ∘ p)
  funext i
  rw [RingHom.map_mulVec f, g7_specialize_square_inverse f _ hp]
  rfl

#print axioms g7_path_eval_extend
#print axioms g7_rational_prefix_lift_readback
end RectangularH3.ThirdG9
