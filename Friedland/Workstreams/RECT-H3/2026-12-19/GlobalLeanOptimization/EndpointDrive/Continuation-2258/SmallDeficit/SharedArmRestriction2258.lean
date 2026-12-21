import SharedArmQuotient2258
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.SmallDeficit
open scoped BigOperators

section
variable {I A B : Type*} [Fintype I] [DecidableEq I]
local notation "Cells" => ((I ⊕ A) → (I ⊕ B) → ℂ)

/-- Sum in the original coordinate space, retaining the two common
cross cells rather than copying them into separate spaces. -/
def armSum2258 (U : I → Submodule ℂ Cells) : (∀ i, U i) →ₗ[ℂ] Cells where
  toFun v := ∑ i, (v i).val
  map_add' v w := by
    change (∑ i, ((v i).val+(w i).val)) = _
    exact Finset.sum_add_distrib
  map_smul' t v := by
    change (∑ i, t • (v i).val) = t • ∑ i, (v i).val
    exact Finset.smul_sum.symm

theorem armSum_injective2258 (U : I → Submodule ℂ Cells)
    (hs : ∀ i (v : U i) p q, p ≠ Sum.inl i → q ≠ Sum.inl i → v.val p q = 0)
    (hd : ∀ i (v : U i), (∀ q : B, v.val (.inl i) (.inr q) = 0) →
      ∀ q, v.val (.inl i) q = 0) :
    Function.Injective (armSum2258 U) := by
  intro v w h
  let z := v - w
  have hzero : armSum2258 U z = 0 := by rw [show z=v-w from rfl,map_sub,h,sub_self]
  have hz (p : I ⊕ A) (q : I ⊕ B) : (∑ i, (z i).val p q) = 0 := by
    simpa only [armSum2258,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.zero_apply]
      using congrFun (congrFun hzero p) q
  have hh := shared_arm_direct2258 (fun i => (z i).val)
    (fun i => hs i (z i)) (fun i => hd i (z i)) hz
  apply sub_eq_zero.mp
  funext i
  exact Subtype.ext (hh i)

omit [DecidableEq I] in
theorem armSum_dimension2258 [Fintype A] [Fintype B] (U : I → Submodule ℂ Cells)
    (hi : Function.Injective (armSum2258 U)) :
    Module.finrank ℂ (LinearMap.range (armSum2258 U)) =
      ∑ i, Module.finrank ℂ (U i) := by
  rw [← (LinearEquiv.ofInjective (armSum2258 U) hi).finrank_eq, Module.finrank_pi_fintype]

/-- Once the true arm preimages are direct, linear conditions on all of
them are jointly independent on the single chart of linear maps. -/
theorem arm_restrictions_surjective2258 (U : I → Submodule ℂ Cells)
    (hi : Function.Injective (armSum2258 U))
    {W : Type*} [AddCommGroup W] [Module ℂ W] :
    Function.Surjective (fun F : Cells →ₗ[ℂ] W => fun i => F.comp (U i).subtype) := by
  classical
  intro f
  let g : (∀ i, U i) →ₗ[ℂ] W := {
    toFun := fun v => ∑ i, f i (v i),
    map_add' v w := by
      change (∑ i, f i (v i + w i)) = _
      simp only [map_add, Finset.sum_add_distrib],
    map_smul' t v := by
      change (∑ i, f i (t • v i)) = t • ∑ i, f i (v i)
      simp only [map_smul, Finset.smul_sum] }
  let e := LinearEquiv.ofInjective (armSum2258 U) hi
  obtain ⟨G,hG⟩ := (g.comp e.symm.toLinearMap).exists_extend
  refine ⟨G,?_⟩
  funext i
  ext v
  let w (j : I) : U j := if h : i=j then h ▸ v else 0
  have hwi : w i = v := dif_pos rfl
  have hwj (j : I) (hj : j≠i) : w j = 0 := dif_neg (Ne.symm hj)
  have hw : armSum2258 U w = v.val := by
    change (∑ j, (w j).val) = v.val
    rw [Finset.sum_eq_single i]
    · rw [hwi]
    · intro j _ hj
      rw [hwj j hj]
      rfl
    · simp
  have hf : g w = f i v := by
    change (∑ j, f j (w j)) = f i v
    rw [Finset.sum_eq_single i]
    · rw [hwi]
    · intro j _ hj
      rw [hwj j hj,map_zero]
    · simp
  have heq : G (armSum2258 U w) = g w := by
    have hh := LinearMap.congr_fun hG (e w)
    change G (armSum2258 U w) = g (e.symm (e w)) at hh
    simpa only [LinearEquiv.symm_apply_apply] using hh
  change G v.val = f i v
  rw [← hw,heq,hf]
end

#print axioms armSum_injective2258
#print axioms armSum_dimension2258
#print axioms arm_restrictions_surjective2258
end RectangularH3.SmallDeficit
