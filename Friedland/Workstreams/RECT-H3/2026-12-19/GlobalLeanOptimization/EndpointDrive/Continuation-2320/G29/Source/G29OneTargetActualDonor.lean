import G29OneTargetCoordinateChart
import G29OneTargetLocal

namespace RectangularH3.G29OneTarget
open Matrix
open scoped BigOperators

/-- One actual recursive donor step. The same adjusted Y' supplies every
coordinate's certificates, and the adjacent quotient F_i is unchanged. -/
theorem choose_actual_donor_step {I J B Q A : Type*}
    [Fintype I] [Fintype J] [Fintype A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup Q] [Module ℂ Q] {k : Nat}
    (P : B →ₗ[ℂ] (Fin k → ℂ)) (qn : B →ₗ[ℂ] Q)
    (Yn : J → B) (Y : I → B)
    (hn : ∀ j, qn (Yn j)=0)
    (hs : Function.Surjective (fun w : J → ℂ => P (∑ j, w j • Yn j)))
    (n m : A → Nat) (old : ∀ a, Fin (n a) → Fin k → ℂ)
    (coef : ∀ a, Fin (m a) → I → ℂ)
    (ho : ∀ a, LinearIndependent ℂ (old a))
    (hc : ∀ a, LinearIndependent ℂ (coef a))
    (hfit : ∀ a, n a + m a≤k) :
    ∃ Y' : I → B, (∀ i, qn (Y' i)=qn (Y i)) ∧ ∀ a,
      LinearIndependent ℂ (Fin.append (old a)
        (fun j => (Matrix.of fun l t => P (Y' t) l).mulVec (coef a j))) := by
  obtain ⟨q,hq⟩ := (donor_common_coordinate_chart n m old coef ho hc hfit).ex
  obtain ⟨Y',hF,hP⟩ :=
    adjust_columns_preserving_next P qn Yn Y (fun i l => q (i,l)) hn hs
  refine ⟨Y',hF,fun a => ?_⟩
  have e : (Matrix.of fun (l : Fin k) (t : I) => P (Y' t) l) =
      Matrix.of (fun l t => q (t,l)) := by
    funext l t
    exact congrFun (hP t) l
  rw [e]
  exact hq a

#print axioms choose_actual_donor_step
end RectangularH3.G29OneTarget
