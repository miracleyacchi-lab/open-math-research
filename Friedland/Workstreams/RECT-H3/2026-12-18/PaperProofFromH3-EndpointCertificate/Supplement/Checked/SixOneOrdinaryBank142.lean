import SixOneOrdinaryCompletion142
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Insert ordinary decomposable columns into the same receiver matrix
whose actual active rows already have the certified partial rank. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix Submodule
noncomputable section
variable {F I J H : Type*} [Field F] [Fintype I] [Fintype J] [Fintype H] {N : ℕ}

def appendOrdinary (M : Matrix (I×J) H F) (a : Fin N → I → F) (b : Fin N → J → F) :
    Matrix (I×J) (H ⊕ Fin N) F :=
  Matrix.of fun ij t => t.elim (fun h => M ij h) (fun n => ordinaryProduct (a n) (b n) ij)

omit [Fintype I] [Fintype J] in
theorem appendOrdinary_range (M : Matrix (I×J) H F)
    (a : Fin N → I → F) (b : Fin N → J → F) :
    LinearMap.range (appendOrdinary M a b).mulVecLin =
      LinearMap.range M.mulVecLin ⊔ span F (Set.range (fun i => ordinaryProduct (a i) (b i))) := by
  rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  have h : Set.range (appendOrdinary M a b).col =
      Set.range M.col ∪ Set.range (fun i => ordinaryProduct (a i) (b i)) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl j => exact Or.inl ⟨j,rfl⟩
      | inr j => exact Or.inr ⟨j,rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨Sum.inl i,rfl⟩
      · exact ⟨Sum.inr i,rfl⟩
  rw [h,Submodule.span_union]

theorem ordinary_bank_surj (M : Matrix (I×J) H F)
    (h : Fintype.card I * Fintype.card J ≤ Module.finrank F (LinearMap.range M.mulVecLin)+N) :
    ∃ (a : Fin N → I → F) (b : Fin N → J → F),
      Function.Surjective (appendOrdinary M a b).mulVec := by
  obtain ⟨a,b,hs⟩ := ordinary_product_completion (LinearMap.range M.mulVecLin) h
  refine ⟨a,b,?_⟩
  change Function.Surjective ((appendOrdinary M a b).mulVecLin)
  apply LinearMap.range_eq_top.mp
  rwa [appendOrdinary_range]

/-- The verified active-test surjection measures actual independent
columns after transposition. Add exactly N ordinary rank-one columns
to cover the remaining receiver dimension. -/
theorem actual_active_plus_ordinary (D : Matrix H (I×J) F)
    (hs : Function.Surjective D.mulVec)
    (hbudget : Fintype.card I * Fintype.card J≤Fintype.card H+N) :
    ∃ (a : Fin N → I → F) (b : Fin N → J → F),
      Function.Surjective (appendOrdinary Dᵀ a b).mulVec := by
  have hr : Module.finrank F (LinearMap.range Dᵀ.mulVecLin)=Fintype.card H := by
    change Dᵀ.rank=Fintype.card H
    rw [Matrix.rank_transpose,Matrix.rank]
    change Function.Surjective D.mulVecLin at hs
    rw [LinearMap.range_eq_top.mpr hs,finrank_top]
    simp
  apply ordinary_bank_surj
  rwa [hr]

#print axioms appendOrdinary_range
#print axioms actual_active_plus_ordinary
#print axioms ordinary_bank_surj
end
end RectangularH3.FirstAxes.SixOne
