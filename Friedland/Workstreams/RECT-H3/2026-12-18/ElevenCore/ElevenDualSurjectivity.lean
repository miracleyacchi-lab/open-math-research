import ElevenMarkedPullback

namespace RectangularH3.ElevenCore

theorem pullback_zero_of_surjective {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F : Ambient m →ₗ[ℂ] V) (hF : Function.Surjective F)
    (β : V →ₗ[ℂ] ℂ) (hz : pullbackCoordinates F β = 0) :
    β = 0 := by
  ext v
  obtain ⟨w,rfl⟩ := hF v
  have hp := pullback_pairing F β w
  rw [hz] at hp
  simpa using hp.symm

/-- A proper image has a nonzero annihilating covector, obtained by
choosing a nonzero vector in the quotient and extending it to a basis. -/
theorem surjective_of_annihilator_zero {U V : Type*}
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]
    (D : U →ₗ[ℂ] V)
    (h : ∀ β : V →ₗ[ℂ] ℂ, β.comp D = 0 → β = 0) :
    Function.Surjective D := by
  classical
  by_contra hn
  have hr : D.range ≠ ⊤ := by
    intro he
    exact hn (LinearMap.range_eq_top.mp he)
  obtain ⟨v,hv⟩ : ∃ v : V, v ∉ D.range := by
    by_contra hh
    push_neg at hh
    exact hr (eq_top_iff.mpr fun v _ => hh v)
  let Q := V ⧸ D.range
  let q : V →ₗ[ℂ] Q := D.range.mkQ
  have hq : q v ≠ 0 := by
    simpa [q, Submodule.Quotient.mk_eq_zero] using hv
  let b := Basis.ofVectorSpace ℂ Q
  have hrep : b.repr (q v) ≠ 0 := by
    intro he
    exact hq (b.repr.injective (by simpa using he))
  obtain ⟨i,hi⟩ : ∃ i, b.repr (q v) i ≠ 0 := by
    by_contra hh
    push_neg at hh
    exact hrep (Finsupp.ext hh)
  let β : V →ₗ[ℂ] ℂ := (b.coord i).comp q
  have ha : β.comp D = 0 := by
    ext u
    have hu : q (D u) = 0 := by
      change D.range.mkQ (D u) = 0
      exact Submodule.Quotient.mk_eq_zero.mpr ⟨u,rfl⟩
    simp [β, hu]
  have hz := h β ha
  have hh := LinearMap.congr_fun hz v
  exact hi (by simpa [β, Basis.coord_apply] using hh)

#print axioms pullback_zero_of_surjective
#print axioms surjective_of_annihilator_zero

end RectangularH3.ElevenCore
