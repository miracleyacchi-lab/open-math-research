import CoreFanNonfullContactCut514
import CoreFanTensorUpper403

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
open scoped TensorProduct

/-- If the omitted marks form a proper coefficient space yet their
images already span the conormal support, the retained actual contact
planes span the native quotient. -/
theorem nonfull_contact_cut515 {I C P W : Type*}
    [Fintype I] [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup W] [Module ℂ W]
    (z : I → C) (B : I → Submodule ℂ W) (U : Finset I)
    (T : C →ₗ[ℂ] P)
    (hK : ker (TensorProduct.map T (LinearMap.id : W →ₗ[ℂ] W)) ≤ range (markedContactSum456 z B))
    (hProper : Submodule.span ℂ {p | ∃ i ∉ U, z i = p} ≠ ⊤)
    (hOnto : Function.Surjective (T.domRestrict (Submodule.span ℂ {p | ∃ i ∉ U, z i = p}))) :
    (⨆ i : U, B i.val) = ⊤ := by
  classical
  let A := Submodule.span ℂ {p | ∃ i ∉ U, z i = p}
  have hN : ¬ ker T ≤ A := by
    intro hKA
    apply hProper
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨v,hv⟩ := hOnto (T y)
    have hn : y-v.val ∈ ker T := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub,show T v.val = T y from hv,sub_self]
    have h := A.add_mem (hKA hn) v.property
    rwa [sub_add_cancel] at h
  have hE : ∃ t ∈ ker T, t ∉ A := by
    by_contra! hh
    exact hN hh
  obtain ⟨t,ht,hOut⟩ := hE
  have hL : ∃ l : Module.Dual ℂ C, l ∈ A.dualAnnihilator ∧ l t ≠ 0 := by
    by_contra! hh
    exact hOut ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A t).mp hh)
  obtain ⟨l,hl,hlt⟩ := hL
  let q := (l t)⁻¹ • l
  apply nonfull_contact_cut514 z B U t q
  · change (l t)⁻¹ * l t = 1
    exact inv_mul_cancel₀ hlt
  · intro i hi
    have h := (Submodule.mem_dualAnnihilator l).mp hl (z i)
      (Submodule.subset_span ⟨i,hi,rfl⟩)
    change (l t)⁻¹ * l (z i) = 0
    rw [h,mul_zero]
  · intro v
    apply hK
    apply LinearMap.mem_ker.mpr
    rw [TensorProduct.map_tmul,LinearMap.mem_ker.mp ht,TensorProduct.zero_tmul]

#print axioms nonfull_contact_cut515
end RectangularH3.FortyEight.SmallWide
