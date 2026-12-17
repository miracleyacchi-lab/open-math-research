import PaperPrincipalChart80
import PaperPivotKernel80

/-! Actual coordinates of the incidence kernel on a nonzero pivot chart. -/
namespace RectangularH3.Paper
open MvPolynomial Matrix
open scoped Matrix
universe u
variable {K I P F : Type u} [Field K] [Fintype P] [DecidableEq P] [Fintype F]

theorem specialize_poly81 (D y : MvPolynomial I K) (x : I → K) (h : aeval x D ≠ 0) :
    specialize80 D x h (algebraMap _ _ y) = aeval x y := by
  change (IsLocalization.Away.lift D (Ne.isUnit h)) (algebraMap _ _ y) = _
  exact IsLocalization.Away.lift_eq D _ y

theorem specialize_inverse81 (D : MvPolynomial I K) (x : I → K) (h : aeval x D ≠ 0) :
    specialize80 D x h (IsLocalization.Away.invSelf D : Principal80 D) = (aeval x D)⁻¹ := by
  have he := congrArg (specialize80 D x h)
    (IsLocalization.Away.mul_invSelf (S := Principal80 D) D)
  rw [map_mul, map_one, specialize_poly81] at he
  calc
    _ = 1 * specialize80 D x h (IsLocalization.Away.invSelf D : Principal80 D) :=
      (one_mul _).symm
    _ = ((aeval x D)⁻¹ * aeval x D) * _ := by rw [inv_mul_cancel₀ h]
    _ = _ := by rw [mul_assoc, he, mul_one]

noncomputable def localPivot81 (A : Matrix P P (MvPolynomial I K))
    (B : Matrix P F (MvPolynomial I K)) (v : F → MvPolynomial I K) (i : P) :
    Principal80 A.det :=
  IsLocalization.Away.invSelf A.det *
    algebraMap _ _ (-(A.adjugate *ᵥ (B *ᵥ v)) i)

theorem localPivot_specializes81 (A : Matrix P P (MvPolynomial I K))
    (B : Matrix P F (MvPolynomial I K)) (v : F → MvPolynomial I K)
    (x : I → K) (h : aeval x A.det ≠ 0) (i : P) :
    specialize80 A.det x h (localPivot81 A B v i) =
      freePivot80 (A.map (aeval x)) (B.map (aeval x)) (aeval x ∘ v) i := by
  let ev := (aeval x : MvPolynomial I K →ₐ[K] K)
  have hd : (A.map ev).det = ev A.det := (ev.toRingHom.map_det A).symm
  have ha : A.adjugate.map ev = (A.map ev).adjugate := ev.toRingHom.map_adjugate A
  rw [localPivot81, map_mul, specialize_inverse81, specialize_poly81]
  change (ev A.det)⁻¹ * ev (-(A.adjugate *ᵥ (B *ᵥ v)) i) = _
  rw [← hd]
  rw [map_neg]
  congr 1
  have hv (j : P) : ev ((B *ᵥ v) j) = (B.map ev *ᵥ (ev ∘ v)) j :=
    ev.toRingHom.map_mulVec B v j
  have hm := ev.toRingHom.map_mulVec A.adjugate (B *ᵥ v) i
  have hb : ev ((A.adjugate *ᵥ (B *ᵥ v)) i) =
      ((A.map ev).adjugate *ᵥ (B.map ev *ᵥ (ev ∘ v))) i := by
    change ev ((A.adjugate *ᵥ (B *ᵥ v)) i) =
      (A.adjugate.map ev *ᵥ (ev ∘ (B *ᵥ v))) i at hm
    have hv' : ev ∘ (B *ᵥ v) = B.map ev *ᵥ (ev ∘ v) := funext hv
    rw [hm, ha, hv']
  exact congrArg Neg.neg hb

#print axioms localPivot_specializes81
end RectangularH3.Paper
