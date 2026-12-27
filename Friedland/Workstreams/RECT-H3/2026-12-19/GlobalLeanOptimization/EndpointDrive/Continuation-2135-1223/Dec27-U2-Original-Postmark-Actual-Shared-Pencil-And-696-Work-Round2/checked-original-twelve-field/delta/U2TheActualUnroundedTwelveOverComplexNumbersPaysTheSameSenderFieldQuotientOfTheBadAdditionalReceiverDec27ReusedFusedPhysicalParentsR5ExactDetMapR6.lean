import SharedSpineActualMatrixCoordinatePivot
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace RectangularH3.Gale
open Matrix Module Submodule LinearMap
noncomputable section

/-- Every nonvanishing ambient minor descends to the *same* finite
physical row/column coordinates over this actual sender field. -/
theorem u2_the_real_ambient_rank_of_any_physical_bank_over_a_post_mark_sender_field_descends_on_one_actual_coordinate_minor_dec27
    {K L I D:Type}[Field K][Field L][Algebra K L][Fintype I][Fintype D](A:Matrix I D K):
    (A.map (algebraMap K L)).rank≤A.rank:=by
  classical
  let f:=algebraMap K L
  let M:=A.map f
  let k:=M.rank
  obtain ⟨I',J',_,r,c,mino⟩:=RectangularH3.SharedSpine.Literal.actual_matrix_rank_coordinate_pivot M k rfl
  let B:=A.submatrix (fun i=>r (.inl i)) (fun j=>c (.inl j))
  have hB:B.det≠0:=by intro z;apply mino;change (B.map f).det=0;exact (f.map_det B).symm.trans (by rw[z,map_zero])
  have le:=Matrix.rank_submatrix_le A (fun i=>r (.inl i)) (fun j=>c (.inl j))
  change B.rank≤A.rank at le
  rw [Matrix.rank_of_det_ne_zero hB,Fintype.card_fin] at le
  exact le

/-- In the true (14) failure branch, a nonzero functional kills the
sender component columns and all killed additional T_j columns of A.
Since the post-mark span is proper, (12) is forced onto its *unsaturated*
arm. This transports the accepted genuine complex (12), not a fresh
assumption of an unsaturated dimension over a transcendental subfield. -/
theorem u2_the_literal_unrounded_complex_twelve_forces_the_exact_unsaturated_post_mark_field_budget_of_a_nonzero_additional_receiver_dual_dec27
    {K L D:Type}[Field K][Field L][Algebra K L][Fintype D]{E j d m:ℕ}
    (A:Matrix (Fin E) D K)(ell:(Fin E→K)→ₗ[K]L)(bad:ell≠0)
    (kill:∀n,ell (A.col n)=0)(true12:min E (j*d+m)≤(A.map (algebraMap K L)).rank):
    finrank K ((Fin E→K) ⧸ span K (Set.range A.col))+j*d+m≤E:=by
  classical
  let X:=span K (Set.range A.col)
  have sub:X≤ell.ker:=by apply span_le.mpr;rintro _ ⟨n,rfl⟩;exact kill n
  have proper:X≠⊤:=by intro e;apply bad;apply LinearMap.ext;intro v;exact sub (e.symm ▸ Submodule.mem_top:v∈X)
  have rank12:=true12.trans (u2_the_real_ambient_rank_of_any_physical_bank_over_a_post_mark_sender_field_descends_on_one_actual_coordinate_minor_dec27 A)
  rw [Matrix.rank_eq_finrank_span_cols] at rank12
  change min E (j*d+m)≤finrank K X at rank12
  have lt:=Submodule.finrank_lt proper
  have eq:=X.finrank_quotient_add_finrank
  simp only [Module.finrank_pi,Fintype.card_fin] at lt eq
  change finrank K ((Fin E→K)⧸X)+j*d+m≤E
  omega
end
end RectangularH3.Gale
