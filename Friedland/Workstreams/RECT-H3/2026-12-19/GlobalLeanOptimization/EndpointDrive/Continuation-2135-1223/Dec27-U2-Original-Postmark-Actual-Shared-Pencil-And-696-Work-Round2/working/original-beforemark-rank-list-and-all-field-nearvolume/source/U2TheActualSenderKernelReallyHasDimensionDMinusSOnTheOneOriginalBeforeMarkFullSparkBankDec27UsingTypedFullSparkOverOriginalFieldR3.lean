import CanonicalU2OnlyTheNewUnroundedNativeScalar661OriginalCriticalMarkedGridFromBothTruePhysicalChartsDec26Part4
import Mathlib.LinearAlgebra.Matrix.Rank
namespace RectangularH3.Gale
open LinearMap Module Matrix Submodule
noncomputable section

/-- Begin with the real precut bank before marking the receiver B. The
true sender's (m+1)d source coordinates occupy distinct physical columns.
The kernel really has t=d−s dimensions, so its projectivized parameters
cost t−1, not an assumed value for a new sender model. -/
theorem u2_the_true_kernel_over_an_actual_before_marks_fullspark_sender_chart_has_the_unrounded_native_t_dimension_dec27
    {K:Type}[Field K]{E m d s b H:ℕ}(we:E=m*d+s)(sd:s≤d)(dh:d≤H)
    (lab:Fin (m+1)↪Fin b)(w:Fin b×Fin H→Fin E→K)
    (live:∀n,n≤E→∀p:Fin n↪Fin b×Fin H,LinearIndependent K (w∘p)):
    let A:Matrix (Fin E) (Fin (m+1)×Fin d) K:=fun i v=>w (lab v.1,Fin.castLEEmb dh v.2) i
    A.rank=E ∧ finrank K A.mulVecLin.ker=d-s:=by
  classical
  intro A
  let sel:Fin (m+1)×Fin d↪Fin b×Fin H:=⟨fun q=>(lab q.1,Fin.castLEEmb dh q.2),by intro x y eq;exact Prod.ext (lab.injective (congrArg Prod.fst eq)) ((Fin.castLEEmb dh).injective (congrArg Prod.snd eq))⟩
  have room:E≤(m+1)*d:=by rw [Nat.add_mul,Nat.one_mul,we];omega
  have full:∀n,n≤finrank K (Fin E→K)→∀p:Fin n↪Fin b×Fin H,LinearIndependent K (w∘p):=by simpa only[Module.finrank_pi,Fintype.card_fin] using live
  have old:=u2_all_parts_of_one_actual_full_spark_bank_on_an_arbitrarily_large_marked_subroster_have_the_unrounded_truncated_original_dimension_dec26 w full sel
  have rank:A.rank=E:=by
    rw [Matrix.rank_eq_finrank_span_cols]
    change finrank K (span K (Set.range (w∘sel)))=E
    simpa only [Module.finrank_pi,Fintype.card_fin,Fintype.card_prod,min_eq_left room] using old
  refine ⟨rank,?_⟩
  have dim:=A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank+finrank K A.mulVecLin.ker=finrank K ((Fin (m+1)×Fin d)→K) at dim
  rw [rank,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.add_mul,Nat.one_mul] at dim
  omega
end
end RectangularH3.Gale
