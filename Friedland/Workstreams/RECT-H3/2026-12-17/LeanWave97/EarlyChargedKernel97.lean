import EarlyChargedAnchors97

/-! The paper's invertible restriction of the full-target kernel to any
chosen j coordinates supplies all the pointwise kernel inputs of the
charged exterior chart, without choosing an unrelated kernel section. -/
namespace RectangularH3.Packet.Overflow
noncomputable section
variable {m k d : ℕ}

def kernelRestriction97 (F : V97 m →ₗ[ℂ] V97 k) (anchor : Fin d ↪ Fin m) :
    LinearMap.ker F →ₗ[ℂ] V97 d :=
  (LinearMap.pi fun q => LinearMap.proj (anchor q)).comp (LinearMap.ker F).subtype

theorem exact_kernel_section97
    (F : V97 m →ₗ[ℂ] V97 k) (anchor : Fin d ↪ Fin m)
    (hb : Function.Bijective (kernelRestriction97 F anchor)) :
    ∃ W : V97 d →ₗ[ℂ] V97 m,
      (∀ t, F (W t)=0) ∧ (∀ u, F u=0 → ∃ t, u=W t) ∧
      (∀ t q, W t (anchor q)=t q) := by
  let E := LinearEquiv.ofBijective (kernelRestriction97 F anchor) hb
  let W := (LinearMap.ker F).subtype.comp E.symm.toLinearMap
  refine ⟨W,?_,?_,?_⟩
  · intro t
    exact (E.symm t).property
  · intro u hu
    let u' : LinearMap.ker F := ⟨u,hu⟩
    exact ⟨E u', congrArg Subtype.val (E.symm_apply_apply u').symm⟩
  · intro t q
    exact congrFun (E.apply_symm_apply t) q

#print axioms exact_kernel_section97
end
end RectangularH3.Packet.Overflow
