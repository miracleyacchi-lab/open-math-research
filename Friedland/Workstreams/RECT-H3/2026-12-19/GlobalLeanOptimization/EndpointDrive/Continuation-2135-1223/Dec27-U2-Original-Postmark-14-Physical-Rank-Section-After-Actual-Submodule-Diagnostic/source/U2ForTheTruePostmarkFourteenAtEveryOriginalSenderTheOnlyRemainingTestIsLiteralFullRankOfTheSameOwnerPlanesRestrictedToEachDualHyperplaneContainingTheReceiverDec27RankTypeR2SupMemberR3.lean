import U2EachActualPhysicalGroupOfOriginalMarkedOwnerPolarsHasExactlyItsSumOfRanksMinusTheRankOfItsLiteralSumForTheUnroundedFourteenDec27RankTypeR2
import Mathlib.LinearAlgebra.Basis.VectorSpace
namespace RectangularH3.Gale
open LinearMap Module Submodule
open scoped BigOperators
noncomputable section
/-- The quantified (14) can be tested without ever parameterising a nonzero
sender M: intersect its ACTUAL owner spaces with a *single* common hyperplane.
Every nonzero sender failure is detected in one such hyperplane; conversely a
linear dependency of these very intersections is that same bad sender. -/
theorem u2_actual_projective_fourteen_is_exactly_the_sum_rank_test_of_its_real_owner_hyperplane_sections_in_the_receiver_annihilator_dec27
 {K V I : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype I]
 (U:I→Submodule K V)(D:Submodule K V):
 let Z := Submodule.pi Set.univ U ⊓ (∑i:I, (LinearMap.proj i : (I→V) →ₗ[K] V)).ker
 (∀M:Z,M≠0→span K (Set.range M.val)⊔D=⊤) ↔
 (∀l:V→ₗ[K]K,l≠0→D≤l.ker→
    (∑i,finrank K (U i ⊓ l.ker : Submodule K V)) =
       finrank K (⨆i,(U i ⊓ l.ker : Submodule K V) : Submodule K V)) := by
 classical
 intro Z
 constructor
 · intro pay l ln hd
   apply (u2_exact_directness_at_every_marked_owner_of_one_group_iff_its_original_sum_loses_no_dimension_dec27 (fun i => U i ⊓ l.ker)).mp
   intro f hu hs
   have mem : f∈Z := ⟨Submodule.mem_pi.mpr (fun i _=>(hu i).1), LinearMap.mem_ker.mpr (by
     simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using hs)⟩
   have zero : f=0 := by
     by_contra nf
     have nz : (⟨f,mem⟩:Z)≠0 := fun h=>nf (congrArg Subtype.val h)
     have full := pay ⟨f,mem⟩ nz
     have incl : span K (Set.range f)⊔D≤l.ker := sup_le
       (Submodule.span_le.mpr (by rintro v ⟨i,rfl⟩; exact (hu i).2)) hd
     rw [show span K (Set.range f)⊔D=⊤ from full] at incl
     exact ln (LinearMap.ker_eq_top.mp (top_unique incl))
   exact fun i=>congrFun zero i
 · intro test M mn
   by_contra bad
   obtain ⟨l,ln,hl⟩ := (span K (Set.range M.val)⊔D).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr bad)
   have dir := (u2_exact_directness_at_every_marked_owner_of_one_group_iff_its_original_sum_loses_no_dimension_dec27 (fun i => U i ⊓ l.ker)).mpr (test l ln (le_trans le_sup_right hl))
   have hm : ∀i,M.val i∈(U i ⊓ l.ker : Submodule K V) := fun i =>
    ⟨Submodule.mem_pi.mp M.property.1 i (Set.mem_univ i), hl (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i)))⟩
   have hs : (∑i,M.val i)=0 := by
     simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using LinearMap.mem_ker.mp M.property.2
   exact mn (Subtype.ext (funext (dir M.val hm hs)))
end
end RectangularH3.Gale
