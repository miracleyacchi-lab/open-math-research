import ContactOpen
import ProjectedTangent

namespace RectangularH3.ThirdG9
open MvPolynomial

/-- G9 Step D, in the physical tensor and arm coordinates. The source at
the special fibre may contain additional normalized columns, but for every
nonzero parameter they must be combinations of the original tangent
columns. The grid interpolation is exactly the existing official bridge. -/
theorem grid_of_literal_star_specialization_next
    {a b c r : ℕ} {I : Type*} [Fintype I]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (z : ℂ → Fin r → Fin c → ℂ)
    (N : Matrix (TensorIndex a b c) I (MvPolynomial Unit ℂ))
    (h0 : Function.Surjective (N.map (eval (fun _ => 0))).mulVec)
    (hfac : ∀ e : ℂ, e ≠ 0 → ∃ C : Matrix (ArmIndex a b c r) I ℂ,
      N.map (eval (fun _ => e)) = tangentMatrix x y (z e) * C) :
    GridSpan a b c r := by
  classical
  have hne : Contact.Generic (fun q : Unit → ℂ => q () ≠ 0) := by
    refine ⟨X (), X_ne_zero _, ?_⟩
    intro q h
    simpa using h
  have hN := Contact.generic_surjective N ⟨fun _ => 0,h0⟩
  obtain ⟨q,hq,hq0⟩ := (hN.and hne).nonempty
  obtain ⟨C,hC⟩ := hfac (q ()) hq0
  have hconst : (fun _ : Unit => q ()) = q := by funext t; cases t; rfl
  rw [hconst] at hC
  rw [hC] at hq
  apply grid_of_complex (complexSpan_of_tangent_matrix x y (z (q ())) ?_)
  intro target
  obtain ⟨u,hu⟩ := hq target
  exact ⟨C.mulVec u, (Matrix.mulVec_mulVec _ _ _).trans hu⟩

#print axioms grid_of_literal_star_specialization_next
end RectangularH3.ThirdG9
