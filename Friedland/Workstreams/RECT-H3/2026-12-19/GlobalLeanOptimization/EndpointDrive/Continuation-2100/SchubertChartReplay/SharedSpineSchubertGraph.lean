import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Fintype.EquivFin
namespace RectangularH3.SharedSpine
open Matrix Function Module

theorem exists_pivot_rows {K : Type} [Field K] {M N : Type}
    [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (A : Matrix M N K) (hA : Injective A.mulVec) :
    ∃ e : N ↪ M, IsUnit (A.submatrix e id) := by
  classical
  have hRank : A.rank = Fintype.card N := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hA, Module.finrank_pi]
  obtain ⟨ι,f,hf,hspan,hli⟩ := exists_linearIndependent' (K:=K) A.row
  let : Finite ι := Finite.of_injective _ hf
  let : Fintype ι := Fintype.ofFinite ι
  have hc : Fintype.card ι = Fintype.card N := by
    have hr := (linearIndependent_iff_card_eq_finrank_span.mp hli)
    rw [Set.finrank, hspan, ← A.rank_eq_finrank_span_row, hRank] at hr
    exact hr
  let z : N ≃ ι := Fintype.equivOfCardEq hc.symm
  let e : N ↪ M := ⟨f ∘ z, hf.comp z.injective⟩
  refine ⟨e, Matrix.vecMul_injective_iff_isUnit.mp (Matrix.vecMul_injective_iff.mpr ?_)⟩
  exact hli.comp z z.injective

noncomputable def pivot_reorder {M N P : Type} [Fintype M] [Fintype N] [Fintype P]
    (e : N ↪ M) (h : Fintype.card M = Fintype.card N + Fintype.card P) :
    N ⊕ P ≃ M := by
  classical
  have hc : Fintype.card P = Fintype.card ((Set.range e)ᶜ : Set M) := by
    rw [Fintype.card_compl_set, Fintype.card_range e, h, Nat.add_sub_cancel_left]
  exact (Equiv.sumCongr e.toEquivRange (Fintype.equivOfCardEq hc)).trans (Equiv.Set.sumCompl _)

theorem pivot_reorder_inl {M N P : Type} [Fintype M] [Fintype N] [Fintype P]
    (e : N ↪ M) (h : Fintype.card M = Fintype.card N + Fintype.card P) (i : N) :
    pivot_reorder e h (Sum.inl i) = e i := by
  classical
  simp [pivot_reorder]

theorem exists_graph_frame {K : Type} [Field K] {M N P : Type}
    [Fintype M] [Fintype N] [Fintype P] [DecidableEq M] [DecidableEq N]
    (A : Matrix M N K) (hA : Injective A.mulVec)
    (h : Fintype.card M = Fintype.card N + Fintype.card P) :
    ∃ (e : N ⊕ P ≃ M) (B : Matrix P N K) (D : Matrix N N K),
      IsUnit D ∧ A = ((fromRows 1 B).submatrix e.symm id) * D := by
  classical
  obtain ⟨i,hi⟩ := exists_pivot_rows A hA
  let e : N ⊕ P ≃ M := pivot_reorder i h
  let D : Matrix N N K := A.submatrix i id
  let C := (A * D⁻¹).submatrix e id
  have hD : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det _).mp hi
  have hfirst : C.toRows₁ = 1 := by
    change (A * D⁻¹).submatrix (e ∘ Sum.inl) id = 1
    rw [Matrix.submatrix_mul _ _ _ id _ bijective_id]
    have he : e ∘ Sum.inl = i := funext (pivot_reorder_inl i h)
    rw [he]
    exact Matrix.mul_nonsing_inv D hD
  refine ⟨e,C.toRows₂,D,hi,?_⟩
  rw [← hfirst,fromRows_toRows]
  have hC : C.submatrix e.symm id = A * D⁻¹ := by
    ext j n
    simp [C]
  rw [hC]
  exact (Matrix.nonsing_inv_mul_cancel_right D A hD).symm
#print axioms exists_pivot_rows
#print axioms exists_graph_frame
end RectangularH3.SharedSpine
