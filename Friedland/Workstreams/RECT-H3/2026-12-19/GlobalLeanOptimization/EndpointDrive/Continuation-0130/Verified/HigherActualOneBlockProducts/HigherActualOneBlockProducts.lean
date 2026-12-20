import HigherActualCoreExtension
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Data.Complex.Basic

namespace RectangularH3.LowDeficit
open Module

/-- Original HIGHER §3, one block change between two literal rows.
The first component reads the existing coordinates; the second is the
new row coordinate. This equivalence explicitly preserves the old kernel. -/
def higher_one_block_kernel_equiv
    {X Y V : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
    (Q : X →ₗ[ℂ] V) (oldRow blockRow : Y →ₗ[ℂ] X) (A : Y →ₗ[ℂ] Y) :
    (LinearMap.ker Q × Y) ≃ₗ[ℂ]
      LinearMap.ker (Q.comp (LinearMap.fst ℂ X Y +
        (oldRow + blockRow.comp A).comp (LinearMap.snd ℂ X Y))) where
  toFun w := ⟨((w.1 : X) - (oldRow + blockRow.comp A) w.2,w.2),by
    have hw := LinearMap.mem_ker.mp w.1.property
    change Q ((w.1 : X) - (oldRow + blockRow.comp A) w.2 +
      (oldRow + blockRow.comp A) w.2) = 0
    rw [sub_add_cancel,hw]⟩
  invFun w := (⟨w.val.1 + (oldRow + blockRow.comp A) w.val.2,w.property⟩,w.val.2)
  left_inv w := by
    apply Prod.ext
    · apply Subtype.ext
      exact sub_add_cancel _ _
    · rfl
  right_inv w := by
    apply Subtype.ext
    apply Prod.ext
    · exact add_sub_cancel_right _ _
    · rfl
  map_add' u v := by
    apply Subtype.ext
    apply Prod.ext
    · change (u.1.val+v.1.val) - (oldRow + blockRow.comp A) (u.2+v.2) =
        (u.1.val-(oldRow + blockRow.comp A) u.2) +
        (v.1.val-(oldRow + blockRow.comp A) v.2)
      rw [map_add]
      abel
    · rfl
  map_smul' z u := by
    apply Subtype.ext
    apply Prod.ext
    · change z • u.1.val - (oldRow + blockRow.comp A) (z • u.2) =
        z • (u.1.val - (oldRow + blockRow.comp A) u.2)
      simp only [map_smul,smul_sub]
    · rfl

/-- The exact resulting kernel basis, with old products retained and
new products read back as (e_new − e_old − λ e_block)⊗v. -/
theorem higher_one_block_product_basis
    {I J X Y V : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
    (Q : X →ₗ[ℂ] V) (oldRow blockRow : Y →ₗ[ℂ] X) (A : Y →ₗ[ℂ] Y)
    (core : Basis I ℂ (LinearMap.ker Q)) (eigen : Basis J ℂ Y) (eigVal : J → ℂ)
    (eig : ∀ j, A (eigen j) = eigVal j • eigen j) :
    ∃ B : Basis (I ⊕ J) ℂ
        (LinearMap.ker (Q.comp (LinearMap.fst ℂ X Y +
          (oldRow + blockRow.comp A).comp (LinearMap.snd ℂ X Y)))),
      (∀ i, (B (.inl i)).val = ((core i).val,0)) ∧
      (∀ j, (B (.inr j)).val =
        (-oldRow (eigen j) - eigVal j • blockRow (eigen j),eigen j)) := by
  let L := higher_one_block_kernel_equiv Q oldRow blockRow A
  refine ⟨(core.prod eigen).map L,?_,?_⟩
  · intro i
    have hh : (core.prod eigen) (.inl i) = (core i,0) :=
      Prod.ext (core.prod_apply_inl_fst eigen i) (core.prod_apply_inl_snd eigen i)
    rw [Basis.map_apply,hh]
    simp [L,higher_one_block_kernel_equiv]
  · intro j
    have hh : (core.prod eigen) (.inr j) = (0,eigen j) :=
      Prod.ext (core.prod_apply_inr_fst eigen j) (core.prod_apply_inr_snd eigen j)
    rw [Basis.map_apply,hh]
    change (0 - (oldRow (eigen j) + blockRow (A (eigen j))),eigen j) = _
    rw [eig,map_smul]
    congr 1
    abel

#print axioms higher_one_block_product_basis
end RectangularH3.LowDeficit
