import FortyEightIncidence
import FortyEightTightExit

/-! The actual mixed-data interface after the two limiting operations.
No independent rank assumption on each column, and no support-existence
assumption on subcodes, is needed. -/
namespace RectangularH3.FortyEight
open Module
variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype I] [Fintype J] {a b n : ℕ}

theorem diagonal_incidence_le [FiniteDimensional K V]
    (S : Submodule K (Fin b → V)) (x : I → V) (A : Matrix I J K)
    (F : Fin b → Submodule K (Dual K V))
    (h : ∀ j, ∀ f ∈ F j, ∀ w ∈ S, f (w j) = 0) :
    colRank (diagonals x F) (LinearMap.range A.mulVecLin) ≤
    (finrank K (incidence S x A) : ℝ) := by
  let T (j : Fin b) := Fin (finrank K (F j))
  let e (j : Fin b) : Basis (T j) K (F j) :=
    @Module.finBasis K (F j) _ _ _ (Module.Free.of_divisionRing K (F j)) _ _
  let f (j : Fin b) (l : T j) := (e j l).val
  have he (j : Fin b) : Submodule.span K (Set.range (f j)) = F j := by
    change Submodule.span K (Set.range ((F j).subtype ∘ (e j))) = _
    rw [Set.range_comp, Submodule.span_image, (e j).span_eq, Submodule.map_subtype_top]
  have hd : diagonals x F = fun j => Submodule.span K (Set.range
      (fun l : T j => fun i => f j l (x i))) := by
    funext j
    change (F j).map (evalLinear x) =
      Submodule.span K (Set.range (evalLinear x ∘ f j))
    rw [Set.range_comp, Submodule.span_image, he]
  rw [hd]
  exact eval_codes_le_incidence S x A f (fun j l => h j _ (e j l).property)

theorem incidence_mixed_data [DecidableEq J]
    (P C : Fin b → Submodule ℂ (Dual ℂ (Fin a → ℂ)))
    (S : Submodule ℂ (Fin b → Fin a → ℂ)) (owner : I → Fin b)
    (x : I → Fin a → ℂ) (A : Matrix I J ℂ)
    (h : UnitTight A) (hn : 0 < Fintype.card I) (hr : 0 < Fintype.card J)
    {Kmax Budget : ℝ}
    (he : OutsideEvaluation owner x (fun j => P j ⊓ C j) (cutSize P C) Kmax n)
    (hf : ∀ j, ∀ f ∈ (P j ⊓ C j : Submodule ℂ (Dual ℂ (Fin a → ℂ))),
      ∀ w ∈ S, f (w j) = 0)
    (hi : (finrank ℂ (incidence S x A) : ℝ) ≤ Budget) :
    MixedData P C owner x (LinearMap.range A.mulVecLin) n Kmax Budget :=
  tight_mixed_data P C owner x A h hn hr he
    ((diagonal_incidence_le S x A (fun j => P j ⊓ C j) hf).trans hi)

#print axioms diagonal_incidence_le
#print axioms incidence_mixed_data
end RectangularH3.FortyEight
