import U2EachActualPhysicalGroupOfOriginalMarkedOwnerPolarsHasExactlyItsSumOfRanksMinusTheRankOfItsLiteralSumForTheUnroundedFourteenDec27RankTypeR2
namespace RectangularH3.Gale
open LinearMap Submodule Module
open scoped BigOperators
noncomputable section
/-- The measured rank of the ENTIRE stack of genuine private rows, not the sum
of ranks from potentially incompatible row-by-row choices. The same original
coordinates are used before and after all (13). This also applies when some
dedicated rows are dependent, empty, or have lower rank than the paper's ps. -/
theorem u2_all_actual_original_private_rows_remove_exactly_the_rank_of_their_joint_physical_weighted_map_from_the_true_single_sender_and_no_more_dec27
 {K V I P:Type}[Field K][AddCommGroup V][Module K V][FiniteDimensional K V][Fintype I][Fintype P]
 (U:I→Submodule K V)(D:P→Submodule K V)(w:P→I→K):
 let A:=Submodule.pi Set.univ U ⊓ (∑i:I,(LinearMap.proj i:(I→V)→ₗ[K]V)).ker
 let weighted:P→(I→V)→ₗ[K]V:=fun p=>∑i:I,w p i • (LinearMap.proj i:(I→V)→ₗ[K]V)
 let all:A→ₗ[K]((p:P)→V⧸D p):=LinearMap.pi fun p=>(D p).mkQ.comp ((weighted p).comp A.subtype)
 let Z:=A ⊓ ⨅p:P,(D p).comap (weighted p)
 finrank K Z + finrank K all.range + finrank K (⨆i,U i : Submodule K V) = ∑i,finrank K (U i):=by
 classical
 intro A weighted all Z
 have kerIff (m:A): m∈all.ker ↔ ∀p,weighted p m.val∈D p:=by
   constructor
   · intro hm p
     exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun (LinearMap.mem_ker.mp hm) p)
   · intro h
     apply LinearMap.mem_ker.mpr
     funext p
     exact (Submodule.Quotient.mk_eq_zero _).mpr (h p)
 let e:all.ker≃ₗ[K]Z := {
  toFun:=fun m=>⟨m.val.val,m.val.property,(Submodule.mem_iInf _).mpr ((kerIff m.val).mp m.property)⟩
  invFun:=fun z=>⟨⟨z.val,z.property.1⟩,(kerIff _).mpr ((Submodule.mem_iInf _).mp z.property.2)⟩
  left_inv:=by intro z;rfl
  right_inv:=by intro z;rfl
  map_add':=by intro z z';rfl
  map_smul':=by intro k z;rfl }
 have first : finrank K A + finrank K (⨆i,U i : Submodule K V) = ∑i,finrank K (U i):=
   u2_the_kernel_of_the_literal_sum_on_the_actual_owner_planes_and_their_physical_sum_have_exactly_the_total_owner_rank_dec27 U
 have privateLoss:=all.finrank_range_add_finrank_ker
 have same:=e.finrank_eq
 omega
end
end RectangularH3.Gale
