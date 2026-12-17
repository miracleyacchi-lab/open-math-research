import FortyEightOwnerCode136
import FortyEightRankDrop
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.FortyEight
open Module Matrix Set
noncomputable section
variable {a b N ρ : ℕ}

def columnEval136 (v : Fin N → Fin a → ℂ) :
    Dual ℂ (Fin a → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun f i := f (v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gradedCut136 (S : Submodule ℂ (Fin b → Fin a → ℂ)) (j : Fin b) :
    Submodule ℂ (Dual ℂ (Fin a → ℂ)) :=
  (column (graded S) j).dualAnnihilator

theorem graded_column_cost136 (S : Submodule ℂ (Fin b → Fin a → ℂ))
    (v : Fin N → Fin a → ℂ) (A : Matrix (Fin N) (Fin ρ) ℂ) :
    colRank (fun j => (gradedCut136 S j).map (columnEval136 v))
      (LinearMap.range A.mulVecLin) ≤ (finrank ℂ (incidence S v A) : ℝ) := by
  let C := gradedCut136 S
  let B (j : Fin b) := Module.finBasis ℂ (↥(C j))
  let f (j : Fin b) (i : Fin (finrank ℂ (C j))) : Dual ℂ (Fin a → ℂ) := (B j i).val
  have hv (j : Fin b) (i : Fin (finrank ℂ (C j))) (w : Fin b → Fin a → ℂ)
      (hw : w ∈ graded S) : f j i (w j) = 0 :=
    (Submodule.mem_dualAnnihilator _).mp (B j i).property _
      (Submodule.mem_map.mpr ⟨w,hw,rfl⟩)
  have h := eval_codes_le_incidence (graded S) v A f hv
  have he (j : Fin b) :
      Submodule.span ℂ (range (fun (i : Fin (finrank ℂ (C j))) => fun k => f j i (v k))) =
      (C j).map (columnEval136 v) := by
    change Submodule.span ℂ (range (((columnEval136 v).comp (C j).subtype) ∘ B j)) = _
    rw [range_comp, ← Submodule.map_span, (B j).span_eq, Submodule.map_comp, Submodule.map_subtype_top]
  have hgrade := graded_incidence_le S v A
  exact (show colRank (fun j => (C j).map (columnEval136 v))
      (LinearMap.range A.mulVecLin) ≤ (finrank ℂ (incidence (graded S) v A) : ℝ) from by
    simpa only [he] using h).trans (Nat.cast_le.mpr hgrade)

#print axioms graded_column_cost136
end
end RectangularH3.FortyEight
