import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
namespace RectangularH3.Gale
open LinearMap Module Submodule
open scoped BigOperators
noncomputable section

/-- Finite families in the same original space, allowing zero, coincident,
overlapping, and non-spanning owner planes. No generic-rank hypotheses. -/
theorem u2_the_kernel_of_the_literal_sum_on_the_actual_owner_planes_and_their_physical_sum_have_exactly_the_total_owner_rank_dec27
 {K V I : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype I]
 (U : I → Submodule K V) :
 let Z := Submodule.pi Set.univ U ⊓ (∑i:I, (LinearMap.proj i : (I→V) →ₗ[K] V)).ker
 finrank K Z + finrank K (⨆i,U i : Submodule K V) = ∑i,finrank K (U i) := by
 classical
 intro Z
 let s : ((i:I) → U i) →ₗ[K] V := {
   toFun := fun f => ∑i, (f i : V)
   map_add' := by intro f g; simp [Finset.sum_add_distrib]
   map_smul' := by intro c f; simp [Finset.smul_sum] }
 have hr : s.range = ⨆ i,U i := by
   apply le_antisymm
   · rintro v ⟨f,rfl⟩
     exact Submodule.sum_mem _ (fun i _ => (le_iSup U i) (f i).property)
   · apply iSup_le
     intro i v hv
     let g : (j:I) → U j := fun j => ⟨if j=i then v else 0, by
       by_cases h : j=i
       · subst j; simpa using hv
       · simp [h]⟩
     exact ⟨g, by change (∑j:I, if j=i then v else 0)=v; simp⟩
 let e : s.ker ≃ₗ[K] Z := {
   toFun := fun f => ⟨fun i => (f.val i : V),
     Submodule.mem_pi.mpr (fun i _ => (f.val i).property), LinearMap.mem_ker.mpr (by
       simpa only [LinearMap.sum_apply, LinearMap.proj_apply] using
         (show (∑ i, (f.val i : V))=0 from f.property))⟩
   invFun := fun f => ⟨fun i => ⟨f.val i,Submodule.mem_pi.mp f.property.1 i (Set.mem_univ i)⟩,
     show (∑i,f.val i)=0 from by
       simpa only [LinearMap.sum_apply, LinearMap.proj_apply] using LinearMap.mem_ker.mp f.property.2⟩
   left_inv := by intro f; rfl
   right_inv := by intro f; rfl
   map_add' := by intro f g; rfl
   map_smul' := by intro k f; rfl }
 rw [←e.finrank_eq, ←hr, add_comm, s.finrank_range_add_finrank_ker]
 exact Module.finrank_pi_fintype K

/-- The exact dimension test is equivalent to the same original receiver
directness in values, not combinatorial disjointness of labels. -/
theorem u2_exact_directness_at_every_marked_owner_of_one_group_iff_its_original_sum_loses_no_dimension_dec27
 {K V I : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype I]
 (U:I→Submodule K V) :
 (∀f:I→V,(∀i,f i∈U i)→(∑i,f i)=0→∀i,f i=0) ↔
 (∑i,finrank K (U i)) = finrank K (⨆i,U i : Submodule K V) := by
 classical
 let Z := Submodule.pi Set.univ U ⊓ (∑i:I, (LinearMap.proj i : (I→V) →ₗ[K] V)).ker
 have dim : finrank K Z + finrank K (⨆i,U i : Submodule K V) = ∑i,finrank K (U i) :=
   u2_the_kernel_of_the_literal_sum_on_the_actual_owner_planes_and_their_physical_sum_have_exactly_the_total_owner_rank_dec27 U
 constructor
 · intro h
   have bz : Z = ⊥ := by
     apply bot_unique
     intro f hf
     have eq : f = 0 := funext <| h f
        (fun i => Submodule.mem_pi.mp hf.1 i (Set.mem_univ i))
        (by simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using LinearMap.mem_ker.mp hf.2)
     exact (Submodule.mem_bot K).mpr eq
   have z : finrank K Z = 0 := Submodule.finrank_eq_zero.mpr bz
   omega
 · intro h f hf hs i
   have z : finrank K Z = 0 := by omega
   have bz : Z = ⊥ := Submodule.finrank_eq_zero.mp z
   have mem : f∈Z := ⟨Submodule.mem_pi.mpr (fun j _ => hf j), LinearMap.mem_ker.mpr (by
     simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using hs)⟩
   rw [bz] at mem
   exact congrFun ((Submodule.mem_bot K).mp mem) i
end
end RectangularH3.Gale
