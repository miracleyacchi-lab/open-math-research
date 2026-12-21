import G29OneTargetFullSpark
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Data.Fin.Tuple.Basic

namespace RectangularH3.G29OneTarget

private theorem extend_old {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    {n : Nat} (old : Fin n → V) (ho : LinearIndependent F old) (m : Nat)
    (hfit : n+m ≤ Module.finrank F V) :
    ∃ ext : Fin m → V, LinearIndependent F (Fin.append old ext) := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, by simpa using ho⟩
  | succ m ih =>
    obtain ⟨u,hu⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := exists_linearIndependent_snoc_of_lt_finrank hu (by omega)
    refine ⟨Fin.snoc u v, ?_⟩
    rwa [Fin.append_snoc]

/-- Actual feasibility for one coordinate's next stage: choose a single
linear map on the complete coefficient space for the next donor's
independent packages, extending the already occupied columns. -/
theorem choose_donor_image_one_coordinate {F B V : Type*}
    [Field F] [AddCommGroup B] [Module F B] [AddCommGroup V] [Module F V]
    [Module.Finite F V]
    {n m : Nat} (old : Fin n → V) (ho : LinearIndependent F old)
    (coeff : Fin m → B) (hc : LinearIndependent F coeff)
    (hfit : n+m ≤ Module.finrank F V) :
    ∃ Y : B →ₗ[F] V, LinearIndependent F (Fin.append old (fun j => Y (coeff j))) := by
  obtain ⟨u,hu⟩ := extend_old old ho m hfit
  obtain ⟨Y,hY⟩ := prescribe_independent_coefficients coeff hc u
  refine ⟨Y, ?_⟩
  have h : (fun j => Y (coeff j)) = u := funext hY
  rw [h]
  exact hu

#print axioms choose_donor_image_one_coordinate
end RectangularH3.G29OneTarget
