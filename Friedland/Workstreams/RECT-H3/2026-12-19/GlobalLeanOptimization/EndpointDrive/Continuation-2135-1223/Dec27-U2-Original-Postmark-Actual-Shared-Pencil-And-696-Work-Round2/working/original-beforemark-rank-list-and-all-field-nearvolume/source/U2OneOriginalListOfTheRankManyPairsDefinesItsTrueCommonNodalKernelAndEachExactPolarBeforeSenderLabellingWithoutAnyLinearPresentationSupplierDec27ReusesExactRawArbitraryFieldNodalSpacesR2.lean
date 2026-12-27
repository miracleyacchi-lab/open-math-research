import PaperGaleCompleteRows1920
import U2AnyActualUnrestrictedRawFieldPeriodConstrainsTheSumOfTheTrueMarkedNativePolarDimensionsWithNoGenericityAssumptionDec26R4
namespace RectangularH3.Gale
open Nodal LinearMap Module Submodule RawArbitraryFieldDimensionDec26
open scoped BigOperators
noncomputable section
abbrev U2ActualOriginalNodalAmbientAtAllMarksDec27 {a b r:ℕ}(px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ):=full px py
abbrev u2_genuine_owner_polar_within_the_fixed_original_nodal_kernel_dec27 {a b r:ℕ}
 (px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ)(p:Fin r):Submodule ℂ (U2ActualOriginalNodalAmbientAtAllMarksDec27 px py):=
 (both px py p).comap (full px py).subtype

/-- Literally reuse the original finite-field/full-polar definitions over ℂ.
The native complex Ann has no independent parameters or mark-list coercions. -/
theorem u2_original_nodal_ann_has_a_unique_literal_representation_in_the_actual_common_tensor_coefficient_kernel_and_exact_fixed_owner_polar_dec27
 {a b r:ℕ}(px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ)(p:Fin r)(F:Fin b→Fin a→ℂ):
 Ann px py p F ↔ ∃!v:U2ActualOriginalNodalAmbientAtAllMarksDec27 px py,
 v∈u2_genuine_owner_polar_within_the_fixed_original_nodal_kernel_dec27 px py p ∧ v.val=F:=by
 classical
 have eq:F∈both px py p ↔ Ann px py p F:=by
  constructor
  · intro own
    refine ⟨?_,?_,?_⟩
    · intro q
      have z:=congrFun (LinearMap.mem_ker.mp own.1) q
      simpa only [allmarks,LinearMap.pi_apply,point_apply,Pi.zero_apply] using z
    · intro i
      have z:=congrFun (LinearMap.mem_ker.mp own.2.2) i
      simpa only [LinearMap.pi_apply,right_apply,Pi.zero_apply] using z
    · intro j
      have z:=congrFun (LinearMap.mem_ker.mp own.2.1) j
      simpa only [LinearMap.pi_apply,left_apply,Pi.zero_apply] using z
  · rintro ⟨base,right,left⟩
    refine ⟨LinearMap.mem_ker.mpr ?_,LinearMap.mem_ker.mpr ?_,LinearMap.mem_ker.mpr ?_⟩
    · funext q
      simpa only [allmarks,LinearMap.pi_apply,point_apply,Pi.zero_apply] using base q
    · funext j
      simpa only [LinearMap.pi_apply,left_apply,Pi.zero_apply] using left j
    · funext i
      simpa only [LinearMap.pi_apply,right_apply,Pi.zero_apply] using right i
 constructor
 · intro ann
   have old:=eq.mpr ann
   exact ⟨⟨F,old.1⟩,⟨old,rfl⟩,fun y same=>Subtype.ext same.2⟩
 · rintro ⟨v,⟨own,repr⟩,_⟩
   apply eq.mp
   rw [←repr]
   exact own
end
end RectangularH3.Gale
