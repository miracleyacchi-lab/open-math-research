import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Matrix.Defs
namespace RectangularH3.PaperPencil
open Matrix IntermediateField
open scoped BigOperators Classical
noncomputable section

/-- Genuine support of the remaining single matrix in a first-direction
kernel case: normalize one actual nonzero entry, pay precisely the
product of actual allowed row/column counts minus one. -/
theorem v24_one_nonzero_matrix_on_actual_allowed_rows_and_columns_has_only_its_true_support_product_minus_one_parameters_dec27
    {K E I J:Type}[Field K][Field E][Algebra K E][Fintype I][Fintype J]
    (D:Matrix I J E)(nz:D≠0)(A:I→Prop)(B:J→Prop)
    (support:∀ i j,¬(A i ∧ B j)→D i j=0):
    ∃ α:E,α≠0 ∧ ∃ P:Finset E,
      P.card+1≤Fintype.card {i:I // A i}*Fintype.card {j:J // B j} ∧
      ∀i j,D i j/α∈IntermediateField.adjoin K (P:Set E) := by
  classical
  obtain ⟨i0,j0,h0⟩:∃ i j,D i j≠0:=by
    by_contra! all
    apply nz;ext i j;exact all i j
  have allow:A i0 ∧ B j0:=by by_contra h;exact h0 (support i0 j0 h)
  let U:Type:={i:I // A i}×{j:J // B j}
  let p0:U:=(⟨i0,allow.1⟩,⟨j0,allow.2⟩)
  let α:=D i0 j0
  let read (p:U):E:=D p.1.1 p.2.1/α
  let P:Finset E:=(Finset.univ.erase p0).image read
  let S:=IntermediateField.adjoin K (P:Set E)
  have pmem (p:U):read p∈S:=by
    by_cases eq:p=p0
    · rw [eq]
      change D i0 j0/α∈S
      have v:D i0 j0/α=1:=div_self h0
      rw [v];exact S.one_mem
    · exact IntermediateField.subset_adjoin K _ <|
      Finset.mem_image.mpr ⟨p,Finset.mem_erase.mpr ⟨eq,Finset.mem_univ _⟩,rfl⟩
  have pc:P.card+1≤Fintype.card U:=by
    have h:=Finset.card_image_le (s:=Finset.univ.erase p0) (f:=read)
    simp only [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] at h
    change P.card≤Fintype.card U-1 at h
    have positive:0<Fintype.card U:=Fintype.card_pos_iff.mpr ⟨p0⟩
    omega
  refine ⟨α,h0,P,?_,?_⟩
  · simpa only [U,Fintype.card_prod] using pc
  · intro i j
    by_cases both:A i ∧ B j
    · exact pmem (⟨i,both.1⟩,⟨j,both.2⟩)
    · rw [support i j both,zero_div]
      exact S.zero_mem

#print axioms v24_one_nonzero_matrix_on_actual_allowed_rows_and_columns_has_only_its_true_support_product_minus_one_parameters_dec27
end
end RectangularH3.PaperPencil
