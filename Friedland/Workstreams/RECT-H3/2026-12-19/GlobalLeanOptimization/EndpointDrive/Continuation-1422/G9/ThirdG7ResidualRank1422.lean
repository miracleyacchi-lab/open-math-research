import ThirdG7ResidualPairing1422
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

namespace RectangularH3.ThirdG9
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
variable (X : Submodule K V) (Y : Submodule K (Dual K V))

theorem g7_before_rank (h : X ≤ Y.dualCoannihilator) :
    finrank K (LinearMap.range (g7EvalBeforeQuot X Y)) =
      finrank K V - finrank K X - finrank K Y := by
  have hl := (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  change finrank K (g7LeftCentre X Y) = finrank K X at hl
  have hk := LinearMap.finrank_range_add_finrank_ker (g7EvalBeforeQuot X Y)
  rw [g7_before_left_ker] at hk
  change _ + finrank K (g7LeftCentre X Y) = finrank K Y.dualCoannihilator at hk
  have hA := Subspace.finrank_add_finrank_dualCoannihilator_eq Y
  omega

omit [Module.Finite K V] in
/-- Supply the hypothesis from the literal prior selected centres,
including repetitions: no independent-choice hypothesis is introduced. -/
theorem g7_prior_span_orthogonal {P Q : Type*} (U : P → V) (W : Q → Dual K V)
    (h : ∀ i j, W j (U i) = 0) :
    Submodule.span K (Set.range U) ≤ (Submodule.span K (Set.range W)).dualCoannihilator := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply (Submodule.mem_dualCoannihilator (U i)).2
  have hs : Submodule.span K (Set.range W) ≤ (Module.Dual.eval K V (U i)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (h i j)
  exact fun f hf => LinearMap.mem_ker.mp (hs hf)

theorem g7_actual_prior_residual_rank {P Q : Type*} (U : P → V) (W : Q → Dual K V)
    (h : ∀ i j, W j (U i) = 0) :
    let X := Submodule.span K (Set.range U)
    let Y := Submodule.span K (Set.range W)
    finrank K (LinearMap.range (g7EvalBeforeQuot X Y)) =
      finrank K V - finrank K X - finrank K Y :=
  g7_before_rank _ _ (g7_prior_span_orthogonal U W h)

#print axioms g7_before_rank
#print axioms g7_actual_prior_residual_rank
end RectangularH3.ThirdG9
