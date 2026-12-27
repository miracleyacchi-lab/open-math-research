import PaperGaleCompleteRows1920
import Mathlib.LinearAlgebra.Pi
namespace RectangularH3.Gale
open Nodal LinearMap Module Submodule
open scoped BigOperators
noncomputable section
def u2_eval_one_coefficient_on_the_actual_two_factor_table_dec27
 {a b:ℕ}(j:Fin b)(i:Fin a): (Fin b→Fin a→ℂ)→ₗ[ℂ]ℂ:=
 (LinearMap.proj i).comp (LinearMap.proj j)
def u2_before_label_common_bilinear_observations_on_every_mark_dec27 {a b r:ℕ}
 (px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ): (Fin b→Fin a→ℂ)→ₗ[ℂ](Fin r→ℂ):=
 LinearMap.pi fun p=>∑j:Fin b,py p j • (∑i:Fin a,px p i • u2_eval_one_coefficient_on_the_actual_two_factor_table_dec27 j i)
abbrev U2ActualOriginalNodalAmbientAtAllMarksDec27 {a b r:ℕ}(px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ):=
 (u2_before_label_common_bilinear_observations_on_every_mark_dec27 px py).ker
def u2_genuine_owner_polar_within_the_fixed_original_nodal_kernel_dec27 {a b r:ℕ}
 (px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ)(p:Fin r):Submodule ℂ (U2ActualOriginalNodalAmbientAtAllMarksDec27 px py):=
 let V:=U2ActualOriginalNodalAmbientAtAllMarksDec27 px py
 let left:(Fin b→Fin a→ℂ)→ₗ[ℂ](Fin a→ℂ):=LinearMap.pi fun i=>∑j:Fin b,py p j • u2_eval_one_coefficient_on_the_actual_two_factor_table_dec27 j i
 let right:(Fin b→Fin a→ℂ)→ₗ[ℂ](Fin b→ℂ):=LinearMap.pi fun j=>∑i:Fin a,px p i • u2_eval_one_coefficient_on_the_actual_two_factor_table_dec27 j i
 (left.comp V.subtype).ker ⊓ (right.comp V.subtype).ker

/-- No choice of p-dependent common space. The very same genuine form
lies in the original Nodal.Ann iff it has a unique representative in
the canonical actual common kernel, belonging to this owner's polar. -/
theorem u2_original_nodal_ann_has_a_unique_literal_representation_in_the_actual_common_tensor_coefficient_kernel_and_exact_fixed_owner_polar_dec27
 {a b r:ℕ}(px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ)(p:Fin r)(F:Fin b→Fin a→ℂ):
 Ann px py p F ↔ ∃!v:U2ActualOriginalNodalAmbientAtAllMarksDec27 px py,
 v∈u2_genuine_owner_polar_within_the_fixed_original_nodal_kernel_dec27 px py p ∧ v.val=F:=by
 classical
 constructor
 · rintro ⟨base,first,second⟩
   have inV:F∈U2ActualOriginalNodalAmbientAtAllMarksDec27 px py:=by
    apply LinearMap.mem_ker.mpr;funext q
    simpa [u2_before_label_common_bilinear_observations_on_every_mark_dec27,
      u2_eval_one_coefficient_on_the_actual_two_factor_table_dec27] using base q
   refine ⟨⟨F,inV⟩,⟨?_,rfl⟩,fun q same=>Subtype.ext same.2⟩
   constructor
   · apply LinearMap.mem_ker.mpr;funext i
     simpa [u2_eval_one_coefficient_on_the_actual_two_factor_table_dec27] using first i
   · apply LinearMap.mem_ker.mpr;funext j
     simpa [u2_eval_one_coefficient_on_the_actual_two_factor_table_dec27] using second j
 · rintro ⟨v,⟨inU,rfl⟩,_⟩
   refine ⟨?_,?_,?_⟩
   · intro q
     simpa [u2_before_label_common_bilinear_observations_on_every_mark_dec27,
      u2_eval_one_coefficient_on_the_actual_two_factor_table_dec27] using congrFun (LinearMap.mem_ker.mp v.property) q
   · intro i
     simpa [u2_eval_one_coefficient_on_the_actual_two_factor_table_dec27] using congrFun (LinearMap.mem_ker.mp inU.1) i
   · intro j
     simpa [u2_eval_one_coefficient_on_the_actual_two_factor_table_dec27] using congrFun (LinearMap.mem_ker.mp inU.2) j
end
end RectangularH3.Gale
