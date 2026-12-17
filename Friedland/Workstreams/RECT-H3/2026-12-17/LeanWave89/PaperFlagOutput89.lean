import PaperCommonDenom81
import PaperPhysicalFlag89

/-! A normalized output chart can use a pivot different from its incidence
chart. Its determinant joins the common denominator, with no extra variable. -/
namespace RectangularH3.Paper
open Matrix MvPolynomial
open scoped Matrix
variable {K V I P : Type} [Field K] [Fintype P] [DecidableEq P]

noncomputable def flagOutput89 (M : Matrix I P (MvPolynomial V K))
    (e : P ↪ I) (guard : MvPolynomial V K) (i : I) (j : P) :
    Principal80 ((M.submatrix e id).det * guard) :=
  fracOnProduct81 _ guard ((M * (M.submatrix e id).adjugate) i j)

theorem flag_output_specializes89 (M : Matrix I P (MvPolynomial V K))
    (e : P ↪ I) (guard : MvPolynomial V K) (x : V → K)
    (h : aeval x ((M.submatrix e id).det * guard) ≠ 0) (i : I) (j : P) :
    specialize80 _ x h (flagOutput89 M e guard i j) =
      ((M.map (aeval x)) * (((M.map (aeval x)).submatrix e id)⁻¹)) i j := by
  let ev : MvPolynomial V K →ₐ[K] K := aeval x
  let A := M.submatrix e id
  have hd : ev A.det = (A.map ev).det := ev.toRingHom.map_det A
  have ha : A.adjugate.map ev = (A.map ev).adjugate := ev.toRingHom.map_adjugate A
  rw [flagOutput89,fracOnProduct_eval81 _ _ _ _ rfl _ h]
  change (ev A.det)⁻¹ * ev ((M*A.adjugate) i j) = _
  have hm : ev ((M*A.adjugate) i j) = ((M.map ev)*(A.map ev).adjugate) i j := by
    change (Matrix.map (M*A.adjugate) ev) i j = _
    rw [Matrix.map_mul,ha]
  change _ = ((M.map ev) * ((A.map ev)⁻¹)) i j
  rw [hd,hm,Matrix.inv_def, Ring.inverse_eq_inv,Matrix.mul_smul]
  rfl

#print axioms flag_output_specializes89
end RectangularH3.Paper
