import G29OneTargetExtend
import G29OneTargetInjectiveChart

namespace RectangularH3.G29OneTarget
open Matrix MvPolynomial
open scoped BigOperators

noncomputable def donorPoly {J : Type*} [Fintype J] {n m k : Nat}
    (old : Fin n → Fin k → ℂ) (coef : Fin m → J → ℂ) :
    Matrix (Fin k) (Fin (n+m)) (MvPolynomial (J × Fin k) ℂ) :=
  fun l j => Fin.append (fun i => C (old i l))
    (fun i => ∑ t, MvPolynomial.X (t,l) * C (coef i t)) j

theorem eval_donorPoly {J : Type*} [Fintype J] {n m k : Nat}
    (old : Fin n → Fin k → ℂ) (coef : Fin m → J → ℂ)
    (q : J × Fin k → ℂ) :
    ((donorPoly old coef).map (eval q)).col = Fin.append old
      (fun j => (Matrix.of fun l t => q (t,l)).mulVec (coef j)) := by
  funext j l
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [donorPoly, Matrix.col_apply, Matrix.map_apply, Fin.append_left, eval_C]
  · simp only [donorPoly, Matrix.col_apply, Matrix.map_apply, Fin.append_right,
      map_sum, map_mul, eval_X, eval_C, Matrix.mulVec_apply_eq_sum, Matrix.of_apply]

/-- All receiver coordinates can use one donor image map, not a different
matrix for each coordinate. Each minor's witness is local, and finite open
intersection chooses the common image map. -/
theorem donor_common_coordinate_chart {J A : Type*} [Fintype J] [Fintype A]
    {k : Nat} (n m : A → Nat)
    (old : ∀ a, Fin (n a) → Fin k → ℂ)
    (coef : ∀ a, Fin (m a) → J → ℂ)
    (ho : ∀ a, LinearIndependent ℂ (old a))
    (hc : ∀ a, LinearIndependent ℂ (coef a))
    (hfit : ∀ a, n a + m a ≤ k) :
    RectangularH3.Packet.Chart (fun q : J × Fin k → ℂ =>
      ∀ a, LinearIndependent ℂ (Fin.append (old a)
        (fun j => (Matrix.of fun l t => q (t,l)).mulVec (coef a j)))) := by
  classical
  apply RectangularH3.Packet.Chart.all
  intro a
  obtain ⟨Y,hY⟩ := choose_donor_image_one_coordinate (old a) (ho a) (coef a) (hc a)
    (by simpa [Module.finrank_fin_fun] using hfit a)
  let B : Matrix (Fin k) J ℂ := Matrix.toLin'.symm Y
  let w : J × Fin k → ℂ := fun p => B p.2 p.1
  have he (j : Fin (m a)) :
      (Matrix.of fun l t => w (t,l)).mulVec (coef a j) = Y (coef a j) := by
    change B.mulVec _ = _
    rw [← Matrix.toLin'_apply, Matrix.toLin'.apply_symm_apply]
  have h0 : Function.Injective ((donorPoly (old a) (coef a)).map (eval w)).mulVec := by
    apply Matrix.mulVec_injective_iff.mpr
    rw [eval_donorPoly]
    simpa only [he] using hY
  apply (chart_injective_of_witness _ _ h0).mono
  intro q hq
  have hh := Matrix.mulVec_injective_iff.mp hq
  rwa [eval_donorPoly] at hh

#print axioms donor_common_coordinate_chart
end RectangularH3.G29OneTarget
