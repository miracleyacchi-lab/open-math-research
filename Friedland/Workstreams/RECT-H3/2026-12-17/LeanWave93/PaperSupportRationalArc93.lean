import PaperSupportPivotJet93
import PaperArcGuard87

/-! The literal support chart on a polynomial physical arc agrees with a
centered scalar numerator over the actual pivot determinant. -/

namespace RectangularH3.Paper
open Matrix Polynomial
open scoped Polynomial Matrix
variable {K P R : Type} [Field K] [Fintype P] [DecidableEq P]

noncomputable def pivotNumerator93 (A : Matrix P P K[X]) (C₁ : Matrix R P K[X])
    (G : Matrix R P K) : Matrix R P K[X] :=
  C₁*A.adjugate - A.det • (G.map C)

theorem pivot_rational_trajectory93 (A : Matrix P P K[X]) (C₁ : Matrix R P K[X])
    (G : Matrix R P K) (t : K) (ht : A.det.eval t ≠ 0) (i : R) (j : P) :
    (pivotNumerator93 A C₁ G i j).eval t / A.det.eval t + G i j =
      (C₁.map (evalRingHom t) * (A.map (evalRingHom t))⁻¹) i j := by
  let ev := evalRingHom t
  have hN : ev ((C₁*A.adjugate) i j) = ((C₁.map ev)*(A.map ev).adjugate) i j := by
    change ((C₁*A.adjugate).map ev) i j = _
    have ha : A.adjugate.map ev = (A.map ev).adjugate := ev.map_adjugate A
    rw [Matrix.map_mul,ha]
  have hd : ev A.det = (A.map ev).det := ev.map_det A
  change ev (((C₁*A.adjugate) i j) - A.det * C (G i j)) / ev A.det + G i j = _
  have hG : ev (C (G i j)) = G i j := eval_C
  rw [map_sub, map_mul, hN, hG, hd, Matrix.inv_def, Ring.inverse_eq_inv,Matrix.mul_smul]
  have ht' : (A.map ev).det ≠ 0 := hd ▸ ht
  change (((C₁.map ev)*(A.map ev).adjugate) i j - (A.map ev).det * G i j) /
      (A.map ev).det + G i j =
    (A.map ev).det⁻¹ * ((C₁.map ev)*(A.map ev).adjugate) i j
  field_simp
  ring

theorem pivot_numerator_at_zero93 (A : Matrix P P K[X]) (C₁ : Matrix R P K[X])
    (hA : A.det.eval 0 ≠ 0) (i : R) (j : P) :
    let G := (A.det.eval 0)⁻¹ • jet0Mat83 (C₁*A.adjugate)
    (pivotNumerator93 A C₁ G i j).eval 0 = 0 ∧
      (pivotNumerator93 A C₁ G i j).derivative.eval 0 / A.det.eval 0 =
      ((A.det.eval 0)⁻¹ • (jet1Mat83 (C₁*A.adjugate) - A.det.derivative.eval 0 • G)) i j := by
  let G := (A.det.eval 0)⁻¹ • jet0Mat83 (C₁*A.adjugate)
  change (pivotNumerator93 A C₁ G i j).eval 0 = 0 ∧ _
  constructor
  · change (((C₁*A.adjugate) i j) - A.det * C (G i j)).eval 0 = 0
    rw [eval_sub, eval_mul, eval_C]
    have hG : A.det.eval 0 • G = jet0Mat83 (C₁*A.adjugate) := by
      dsimp only [G]
      rw [smul_smul, mul_inv_cancel₀ hA,one_smul]
    exact sub_eq_zero.mpr (congrArg (fun X : Matrix R P K => X i j) hG).symm
  · change ((((C₁*A.adjugate) i j) - A.det * C (G i j)).derivative).eval 0 /
      A.det.eval 0 = _
    rw [derivative_sub, derivative_mul, derivative_C, mul_zero, add_zero,eval_sub,eval_mul,eval_C]
    change _ = (A.det.eval 0)⁻¹ *
      ((jet1Mat83 (C₁*A.adjugate)) i j - A.det.derivative.eval 0 * G i j)
    rw [div_eq_mul_inv, mul_comm]
    rfl

#print axioms pivot_rational_trajectory93
#print axioms pivot_numerator_at_zero93
end RectangularH3.Paper
