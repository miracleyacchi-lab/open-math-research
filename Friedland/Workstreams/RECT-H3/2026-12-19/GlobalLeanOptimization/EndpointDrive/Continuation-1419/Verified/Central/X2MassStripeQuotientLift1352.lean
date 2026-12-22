import X2SameMarkerMassStripe1352
import X2OntoRefinement0245

namespace RectangularH3.X2
open Module Submodule

variable {k F R I : Type*} [Field k] [Fintype F] [DecidableEq F] [Fintype R] [Fintype I]

/-- Give the same stripe colouring a genuine onto linear lift into the
second receiver space, with the exact exceptional quotient B′. No
component of the colour table is changed by the lift. -/
theorem mass_stripe_quotient_lift1352
    (a : R ↪ F) (l₀ : F) (h₀ : l₀ ∉ Set.range a)
    (B' : Submodule k (I → k))
    (hsize : finrank k (I → k) ≤ finrank k (F → k))
    (hquot : finrank k ((I → k) ⧸ B') ≤ finrank k (Option R → k)) :
    ∃ Y : (F → k) →ₗ[k] (I → k), Function.Surjective Y ∧
      ∃ L : (Option R → k) →ₗ[k] ((I → k) ⧸ B'), Function.Surjective L ∧
        ∀ f, B'.mkQ (Y (Pi.basisFun k F f)) = L (massStripeY1352 a f) := by
  classical
  let T := Fintype.linearCombination k (massStripeY1352 (k:=k) a)
  obtain ⟨inj,hinj⟩ := finrank_le_iff_exists_linearMap.mp hquot
  obtain ⟨L,hL⟩ := inj.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hLo : Function.Surjective L := fun x => ⟨inj x, LinearMap.congr_fun hL x⟩
  have hTo : Function.Surjective T := by
    change Function.Surjective (Fintype.linearCombination k (massStripeY1352 a))
    rw [← span_range_eq_top_iff_surjective_fintypeLinearCombination]
    let U := Submodule.span k (Set.range (massStripeY1352 (k:=k) a))
    have hNone : (Pi.single none 1 : Option R→k) ∈ U := by
      rw [← mass_stripe_nonprimary1352 a l₀ h₀]
      exact Submodule.subset_span ⟨l₀,rfl⟩
    have hSome (r : R) : (Pi.single (some r) 1 : Option R→k) ∈ U := by
      have h : massStripeY1352 (k:=k) a (a r) ∈ U := Submodule.subset_span ⟨a r,rfl⟩
      rw [mass_stripe_primary1352] at h
      have hh := U.sub_mem h hNone
      rwa [add_sub_cancel_left] at hh
    have hBasis : Submodule.span k (Set.range (Pi.basisFun k (Option R))) ≤ U := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m,rfl⟩
      have he : Pi.basisFun k (Option R) m = (Pi.single m 1 : Option R→k) := by
        ext j
        simp [Pi.basisFun_apply,Pi.single_apply]
      rw [he]
      cases m with
      | none => exact hNone
      | some r => exact hSome r
    rw [Basis.span_eq] at hBasis
    exact top_unique hBasis
  obtain ⟨Y,hYo,hY⟩ := onto_factor_same_target_0245 (L.comp T) B'.mkQ (hLo.comp hTo)
    B'.mkQ_surjective hsize
  refine ⟨Y,hYo,L,hLo,?_⟩
  intro f
  have he := LinearMap.congr_fun hY (Pi.basisFun k F f)
  change B'.mkQ (Y _) = L (T _) at he
  simpa [T,Pi.basisFun_apply,Fintype.linearCombination_apply_single] using he

#print axioms mass_stripe_quotient_lift1352
end RectangularH3.X2
