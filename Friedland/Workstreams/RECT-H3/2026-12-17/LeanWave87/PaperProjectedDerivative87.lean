import PaperRankMinor85
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A rank-q actual derivative realizes every prescribed velocity in q
selected physical output coordinates, using only genuine input directions. -/
namespace RectangularH3.Paper
open Matrix
open scoped BigOperators Matrix
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

theorem projected_derivative_surj87 (M : Matrix I J K) :
    ∃ r : Fin M.rank ↪ I,
      Function.Surjective (fun v : J → K => fun i => (M *ᵥ v) (r i)) := by
  classical
  obtain ⟨r,c,h⟩ := physical_rank_minor85 M
  let N := M.submatrix r c
  have hs : Function.Surjective N.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det N).mpr (Ne.isUnit h))
  refine ⟨r,fun target => ?_⟩
  obtain ⟨a, ha⟩ := hs target
  let v : J → K := fun j => ∑ l, if c l = j then a l else 0
  refine ⟨v,funext (fun i => ?_)⟩
  rw [← ha]
  simp only [v,Matrix.mulVec,dotProduct,Matrix.submatrix_apply,N,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp [mul_ite, eq_comm]

#print axioms projected_derivative_surj87
end RectangularH3.Paper
