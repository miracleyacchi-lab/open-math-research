import U2WithArbitrarilyManyGenuineDedicatedReceiverRowsAtAnyFixedCoefficientsTheRemainingSenderRankIsExactlyOriginalOwnerRankBillMinusItsSumRankAndTheActualJointPrivateLossDec27RankTypeR2
import Mathlib.LinearAlgebra.Basis.VectorSpace
namespace RectangularH3.Gale
open LinearMap Submodule Module
open scoped BigOperators
noncomputable section

/-- Test (14) on the ACTUAL post-(13) subspace. For one nonzero dual
row killing the shared receiver, cut the genuine owners by its kernel,
then apply the identical private weight matrix into the SAME private
receiver quotients; row ranks need never be presumed independent. -/
theorem u2_for_an_arbitrary_number_of_original_private_rows_fourteen_on_the_true_postprivate_kernel_is_equivalent_to_the_exact_original_rank_bill_after_every_shared_dual_hyperplane_cut_dec27
 {K V I P:Type}[Field K][AddCommGroup V][Module K V][FiniteDimensional K V][Fintype I][Fintype P]
 (U:I→Submodule K V)(D:P→Submodule K V)(w:P→I→K)(S:Submodule K V):
 let A:=(fun T:I→Submodule K V=>Submodule.pi Set.univ T ⊓ (∑i:I,(LinearMap.proj i:(I→V)→ₗ[K]V)).ker)
 let weighted:P→(I→V)→ₗ[K]V:=fun p=>∑i:I,w p i • (LinearMap.proj i:(I→V)→ₗ[K]V)
 let stack:∀T:I→Submodule K V,A T→ₗ[K]((p:P)→V⧸D p):=fun T=>LinearMap.pi fun p=>(D p).mkQ.comp ((weighted p).comp (A T).subtype)
 let Q:=⨅p:P,(D p).comap (weighted p)
 let Z:=A U ⊓ Q
 (∀M:Z,M≠0→span K (Set.range M.val)⊔S=⊤) ↔
 (∀l:V→ₗ[K]K,l≠0→S≤l.ker→let T:=fun i=>U i⊓l.ker;
    finrank K (stack T).range + finrank K (⨆i:I,T i : Submodule K V) = ∑i:I,finrank K (T i)) := by
 classical
 intro A weighted stack Q Z
 have dimension (T:I→Submodule K V):
    finrank K (A T ⊓ Q : Submodule K (I→V)) + finrank K (stack T).range + finrank K (⨆i,T i : Submodule K V) = ∑i,finrank K (T i) :=
   u2_all_actual_original_private_rows_remove_exactly_the_rank_of_their_joint_physical_weighted_map_from_the_true_single_sender_and_no_more_dec27 T D w
 constructor
 · intro pay l ln hS T
   have inc:T≤U := fun i=>inf_le_left
   have ed:A T≤A U:=by
     intro v hv
     exact ⟨Submodule.mem_pi.mpr (fun i hi=>inc i (Submodule.mem_pi.mp hv.1 i hi)),hv.2⟩
   have clear:A T ⊓ Q=⊥:=by
     apply bot_unique
     intro v hv
     have mem:v∈Z:=⟨ed hv.1,hv.2⟩
     apply (Submodule.mem_bot K).mpr
     by_contra ne
     have nz:(⟨v,mem⟩:Z)≠0:=fun e=>ne (congrArg Subtype.val e)
     have full:span K (Set.range v)⊔S=⊤:=pay ⟨v,mem⟩ nz
     have small:span K (Set.range v)⊔S≤l.ker:=sup_le (Submodule.span_le.mpr (by
       rintro z ⟨i,rfl⟩
       exact (Submodule.mem_pi.mp hv.1.1 i (Set.mem_univ i)).2)) hS
     rw [full] at small
     exact ln (LinearMap.ker_eq_top.mp (top_unique small))
   have z:finrank K (A T ⊓ Q : Submodule K (I→V))=0:=Submodule.finrank_eq_zero.mpr clear
   have eq:=dimension T
   omega
 · intro rank M nz
   by_contra bad
   obtain ⟨l,ln,hs⟩:=(span K (Set.range M.val)⊔S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr bad)
   let T:=fun i=>U i⊓l.ker
   have eq:finrank K (stack T).range+finrank K (⨆i,T i : Submodule K V)=∑i,finrank K (T i):=
     rank l ln (le_trans le_sup_right hs)
   have bill:=dimension T
   have z:finrank K (A T ⊓ Q : Submodule K (I→V))=0:=by omega
   have mem:M.val∈(A T ⊓ Q : Submodule K (I→V)):=⟨⟨Submodule.mem_pi.mpr (fun i hi=>
      ⟨Submodule.mem_pi.mp M.property.1.1 i hi,hs (le_sup_left (Submodule.subset_span (Set.mem_range_self i)))⟩),M.property.1.2⟩,M.property.2⟩
   rw [Submodule.finrank_eq_zero.mp z] at mem
   exact nz (Subtype.ext ((Submodule.mem_bot K).mp mem))
end
end RectangularH3.Gale
