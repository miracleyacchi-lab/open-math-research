import X2RetainedNativeRecord1818

namespace RectangularH3.X2
open Module LinearMap Submodule

variable {F N : Type} [Fintype N]

/-- Read the actual (77) source inclusions back as the memberships and
pair assumptions consumed by the literal fixed chart; all subspaces are
computed with the exact same J. -/
theorem x2_retained_same_owner_incidence1818
    (J : (F → ℂ) →ₗ[ℂ] (N → ℂ)) (hJ : Function.Injective J)
    (U Next Out : Submodule ℂ (N → ℂ))
    (hU : J.range = U)
    (W WP : Submodule ℂ (F → ℂ)) (Ds : (F → ℂ) →ₗ[ℂ] (F → ℂ))
    (hW : (Next.mkQ.comp J).ker = W)
    (hStar : (WP.map Ds).map J ≤ U ⊓ Out)
    (hDis : Disjoint (U ⊓ Next) (U ⊓ Out))
    (hN : finrank ℂ U + finrank ℂ Next = Fintype.card N + finrank ℂ (U ⊓ Next : Submodule ℂ (N → ℂ)))
    (hO : finrank ℂ U + finrank ℂ Out = Fintype.card N + finrank ℂ (U ⊓ Out : Submodule ℂ (N → ℂ))) :
    let O := (Out.mkQ.comp J).ker
    U ⊔ Next = ⊤ ∧ U ⊔ Out = ⊤ ∧ Disjoint W O ∧ WP.map Ds ≤ O := by
  intro O
  have hNext := Submodule.finrank_sup_add_finrank_inf_eq U Next
  have hOut := Submodule.finrank_sup_add_finrank_inf_eq U Out
  have hAmb : finrank ℂ (N → ℂ) = Fintype.card N := Module.finrank_fintype_fun_eq_card ℂ
  refine ⟨Submodule.eq_top_of_finrank_eq (by omega),
    Submodule.eq_top_of_finrank_eq (by omega),?_,?_⟩
  · apply Submodule.disjoint_def.mpr
    intro q hq hOq
    have hUq : J q ∈ U := hU ▸ (show J q ∈ J.range from ⟨q,rfl⟩)
    have hqn : q ∈ (Next.mkQ.comp J).ker := hW.symm ▸ hq
    have hNq : J q ∈ Next := (Submodule.Quotient.mk_eq_zero Next).mp hqn
    have hVq : J q ∈ Out := (Submodule.Quotient.mk_eq_zero Out).mp hOq
    exact hJ ((Submodule.disjoint_def.mp hDis _ ⟨hUq,hNq⟩ ⟨hUq,hVq⟩).trans J.map_zero.symm)
  · intro q hq
    exact (Submodule.Quotient.mk_eq_zero Out).mpr ((hStar ⟨q,hq,rfl⟩).2)

#print axioms x2_retained_same_owner_incidence1818
end RectangularH3.X2
