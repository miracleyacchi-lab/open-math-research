import FortyEightPivot136
import FortyEightPivotProvenance136
import Mathlib.LinearAlgebra.StdBasis

namespace RectangularH3.FortyEight
open Matrix
open scoped Matrix
noncomputable section
variable {F P Q : Type*} [Field F] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

theorem pivotParam_single136 (A : Matrix P P F) (B : Matrix P Q F) (j : Q) :
    pivotParam136 A B (Pi.single j 1) =
      ((fun i => pivotColumn136 A B j (Sum.inl i)), (fun i => pivotColumn136 A B j (Sum.inr i))) := by
  apply Prod.ext
  · funext i
    change -(((A.adjugate * B) i) ⬝ᵥ Pi.single j 1) = -((A.adjugate * B) i j)
    rw [dotProduct_single_one]
  · funext i
    change A.det * (Pi.single j 1 : Q → F) i = if i = j then A.det else 0
    by_cases h : i = j
    · subst i
      simp
    · simp [h]

theorem pivotColumns_independent136 (A : Matrix P P F) (B : Matrix P Q F) (hd : A.det ≠ 0) :
    LinearIndependent F (fun j =>
      ((fun i => pivotColumn136 A B j (Sum.inl i)), (fun i => pivotColumn136 A B j (Sum.inr i)))) := by
  have h : LinearIndependent F (fun j : Q => (Pi.single j 1 : Q → F)) :=
    by
      have hb : (fun j : Q => (Pi.single j 1 : Q → F)) = Pi.basisFun F Q :=
        funext (fun j => (Pi.basisFun_apply F Q j).symm)
      rw [hb]
      exact (Pi.basisFun F Q).linearIndependent
  have hi := h.map' (pivotParam136 A B) (LinearMap.ker_eq_bot.mpr (pivotParam_injective136 A B hd))
  have he := funext (pivotParam_single136 A B)
  rw [← he]
  exact hi

theorem pivotColumns_span136 (A : Matrix P P F) (B : Matrix P Q F) (hd : A.det ≠ 0) :
    Submodule.span F (Set.range (fun j =>
      ((fun i => pivotColumn136 A B j (Sum.inl i)), (fun i => pivotColumn136 A B j (Sum.inr i))))) =
      LinearMap.ker (ownerBlock136 A B) := by
  have he : (fun j => ((fun i => pivotColumn136 A B j (Sum.inl i)),
      (fun i => pivotColumn136 A B j (Sum.inr i)))) =
      (pivotParam136 A B) ∘ (Pi.basisFun F Q) := by
    funext j
    simpa only [Function.comp_apply, Pi.basisFun_apply] using (pivotParam_single136 A B j).symm
  rw [he, Set.range_comp, ← Submodule.map_span, (Pi.basisFun F Q).span_eq,
    ← LinearMap.range_eq_map, pivotParam_ker136 A B hd]

#print axioms pivotColumns_span136
#print axioms pivotColumns_independent136
end
end RectangularH3.FortyEight
