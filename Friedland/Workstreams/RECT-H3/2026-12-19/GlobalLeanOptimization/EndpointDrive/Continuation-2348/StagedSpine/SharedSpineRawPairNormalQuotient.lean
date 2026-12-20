import Mathlib.LinearAlgebra.Dual.Lemmas

namespace RectangularH3.SharedSpine
open Module LinearMap
variable {K V E : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]

/-- The original raw pair normals, zero on all radial rows and the two
moving arms, are exactly the pullbacks of the normals to the literal pair
tangent in the physical radial quotient. -/
theorem raw_pair_normal_is_quotient_annihilator (R T : Submodule K V) :
    (((T.map R.mkQ).dualAnnihilator).map R.mkQ.dualMap :
        Submodule K (Dual K V)) = (R ⊔ T).dualAnnihilator := by
  ext f
  rw [Submodule.dualAnnihilator_sup_eq, Submodule.mem_inf]
  constructor
  · rintro ⟨g,hg,rfl⟩
    have hg' := (Submodule.mem_dualAnnihilator g).mp
      (show g ∈ (T.map R.mkQ).dualAnnihilator from hg)
    constructor
    · rw [Submodule.mem_dualAnnihilator]
      intro v hv
      change g (R.mkQ v) = 0
      have hh : R.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero (p := R)).mpr hv
      rw [hh,map_zero]
    · rw [Submodule.mem_dualAnnihilator]
      intro v hv
      exact hg' _ (Submodule.mem_map_of_mem hv)
  · rintro ⟨hR,hT⟩
    rw [Submodule.mem_dualAnnihilator] at hR hT
    let g := R.liftQ f (fun v hv => hR v hv)
    refine ⟨g, ?_, ?_⟩
    · apply (Submodule.mem_dualAnnihilator g).mpr
      rintro _ ⟨v,hv,rfl⟩
      exact hT v hv
    · apply LinearMap.ext
      intro v
      rfl

/-- Exact readback for Schubert evaluation under the common coordinate rows
fixed on the raw normal space. No per-mark coordinate isomorphism is chosen. -/
theorem raw_pair_normal_coordinate_readback (R : Submodule K V)
    (Coords : Dual K V →ₗ[K] E)
    (hCoord : Function.Bijective (Coords.domRestrict R.dualAnnihilator)) :
    ∃ e : Dual K (V ⧸ R) ≃ₗ[K] E,
      (∀ g : Dual K (V ⧸ R), e g = Coords (R.mkQ.dualMap g)) ∧
      (∀ T' : Submodule K V,
        ((R ⊔ T').dualAnnihilator).map Coords =
          (T'.map R.mkQ).dualAnnihilator.map e.toLinearMap) := by
  let e₀ := Submodule.dualQuotEquivDualAnnihilator R
  let e₁ := LinearEquiv.ofBijective (Coords.domRestrict R.dualAnnihilator) hCoord
  let e := e₀.trans e₁
  have he (g : Dual K (V ⧸ R)) : e g = Coords (R.mkQ.dualMap g) := rfl
  refine ⟨e,he,?_⟩
  intro T'
  rw [← raw_pair_normal_is_quotient_annihilator, ← Submodule.map_comp]
  congr 1

#print axioms raw_pair_normal_coordinate_readback
end RectangularH3.SharedSpine
