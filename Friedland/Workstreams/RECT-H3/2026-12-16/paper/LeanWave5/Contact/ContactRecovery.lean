import ContactProjection
import ContactFreshDual

namespace RectangularH3.Contact
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- CROSS_COST §3 recovery on one marked tangent. -/
theorem recover_contact_intersection (π : V →ₗ[K] W) (S T : Submodule K V)
    (h : Function.Injective (π.comp (S ⊔ T).subtype)) :
    (S.map π).comap π ⊓ T = S ⊓ T := by
  apply le_antisymm
  · rintro x ⟨hx,ht⟩
    obtain ⟨y,hy,hxy⟩ : ∃ y ∈ S, π y = π x := hx
    have hEq := h (show (π.comp (S ⊔ T).subtype) ⟨y,(show S ≤ S ⊔ T from le_sup_left) hy⟩ = (π.comp (S ⊔ T).subtype) ⟨x,(show T ≤ S ⊔ T from le_sup_right) ht⟩ from hxy)
    have he : y = x := congrArg Subtype.val hEq
    exact ⟨he ▸ hy,ht⟩
  · rintro x ⟨hs,ht⟩
    exact ⟨⟨x,hs,rfl⟩,ht⟩

/-- Recovery of the entire moving space from its marked intersections. -/
theorem recover_contact_space {I : Type*} [Fintype I]
    (π : V →ₗ[K] W) (S : Submodule K V) (T : I → Submodule K V)
    (h : ∀ i, Function.Injective (π.comp (S ⊔ T i).subtype))
    (hc : Finset.univ.sup (fun i => S ⊓ T i) = S) :
    Finset.univ.sup (fun i => (S.map π).comap π ⊓ T i) = S := by
  simpa only [recover_contact_intersection π S _ (h _)] using hc

#print axioms recover_contact_space

variable {A B : Type*} [Fintype A] [Fintype B] [FiniteDimensional K V]

/-- A single product performs both the recovery and conormal cuts.
CROSS_COST §3 also requires a separate incidence dimension comparison. -/
theorem generic_recover_and_cut {I J : Type*} [Fintype I] [Fintype J]
    (Q : (A × B → K) →ₗ[K] V) (hQ : Function.Surjective Q)
    (S : Submodule K V) (T : I → Submodule K V)
    (ht : ∀ i, S ⊔ T i ≠ ⊤)
    (hc : Finset.univ.sup (fun i => S ⊓ T i) = S)
    (F : J → Submodule K (Module.Dual K V)) (hf : ∀ j, F j ≠ ⊥) :
    Generic (fun z =>
      let π := (K ∙ Q (freshProduct z)).mkQ
      Finset.univ.sup (fun i => (S.map π).comap π ⊓ T i) = S ∧
      ∀ j, Module.finrank K (LinearMap.ker (conormalEval (F j) (Q (freshProduct z)))) + 1 =
        Module.finrank K (F j)) := by
  apply ((generic_projection_preserves Q hQ (fun i => S ⊔ T i) ht).and
    (generic_conormal_cut Q hQ F hf)).mono
  intro z ⟨hz,hy⟩
  exact ⟨recover_contact_space _ S T hz hc,hy⟩

#print axioms generic_recover_and_cut
end RectangularH3.Contact
