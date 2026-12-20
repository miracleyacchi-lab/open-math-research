import SharedSpineActualOriginalNormalMvChart
import Mathlib.Algebra.MvPolynomial.Rename

namespace RectangularH3.SharedSpine.Literal
open Matrix MvPolynomial Module LinearMap

/-- Keep all original raw coordinates verbatim and append only the
chosen normal frame's free column coordinates once. -/
noncomputable def actual_free_normal_polynomial
    {Z q : Type*} [Fintype q] {a b c : ℕ}
    (P : Matrix (RawIndex a b c) q (MvPolynomial Z ℂ)) :
    RawIndex a b c → MvPolynomial (Z ⊕ q) ℂ :=
  (P.map (MvPolynomial.rename Sum.inl)) *ᵥ (fun j => MvPolynomial.X (.inr j))

theorem actual_free_normal_polynomial_eval
    {Z q : Type*} [Fintype q] {a b c : ℕ}
    (P : Matrix (RawIndex a b c) q (MvPolynomial Z ℂ)) (v : Z → ℂ) (u : q → ℂ) :
    (fun i => MvPolynomial.eval (Sum.elim v u) (actual_free_normal_polynomial P i)) =
      P.map (MvPolynomial.eval v) *ᵥ u := by
  funext i
  simp [actual_free_normal_polynomial,Matrix.mulVec,dotProduct,MvPolynomial.eval_rename,
    Function.comp_def]

/-- The raw X,Y,Z part of this very same extension remains literal. -/
theorem actual_free_normal_lift_raw_eval {Z q : Type*}
    (v : Z → ℂ) (u : q → ℂ) (f : MvPolynomial Z ℂ) :
    MvPolynomial.eval (Sum.elim v u) (MvPolynomial.rename Sum.inl f) = MvPolynomial.eval v f := by
  simp [MvPolynomial.eval_rename,Function.comp_def]

#print axioms actual_free_normal_polynomial_eval
end RectangularH3.SharedSpine.Literal
