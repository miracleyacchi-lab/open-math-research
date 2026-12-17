import PaperRankMinor85
import Mathlib.Logic.Equiv.Set

/-! Extend real pivot index embeddings to equivalences with their actual
unused rows or columns. No arbitrary row and column permutation is assumed. -/
namespace RectangularH3.Paper
open Matrix
variable {A B : Type*}

def pivotRest85 (e : A ↪ B) := {j : B // j ∉ Set.range e}

noncomputable def pivotPartition85 (e : A ↪ B) : A ⊕ pivotRest85 e ≃ B := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans (Equiv.sumCompl (fun j : B => j ∈ Set.range e))

theorem pivotPartition_left85 (e : A ↪ B) (a : A) :
    pivotPartition85 e (.inl a)=e a := by
  classical
  rfl

theorem pivotBlock85 {K I J : Type} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) :
    ∃ (r : Fin M.rank ↪ I) (c : Fin M.rank ↪ J),
      ((M.submatrix (pivotPartition85 r) (pivotPartition85 c)).toBlocks₁₁).det ≠ 0 := by
  obtain ⟨r,c,hr⟩ := physical_rank_minor85 M
  refine ⟨r,c,?_⟩
  have h : (M.submatrix (pivotPartition85 r) (pivotPartition85 c)).toBlocks₁₁ =
      M.submatrix r c := by
    apply Matrix.ext
    intro x y
    change M (pivotPartition85 r (.inl x)) (pivotPartition85 c (.inl y))=_
    rw [pivotPartition_left85,pivotPartition_left85]
    rfl
  rwa [h]

#print axioms pivotBlock85
end RectangularH3.Paper
