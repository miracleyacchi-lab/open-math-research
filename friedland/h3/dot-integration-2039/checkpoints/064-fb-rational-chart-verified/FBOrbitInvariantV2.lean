import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.Submodule.Map

/- Scoped algebraic transfer for the *broader* original V.4 orbit property.
   It is deliberately not the native common-dx raw alias bank. -/
namespace RectangularH3.FBOriginalV24

section Record
variable {K I State G Witness : Type*} [CommRing K]

/-- If a chosen nonzero polynomial excludes an invariant obstruction and the
    actual arm-preserving orbit can meet every nonzero polynomial condition,
    the obstruction cannot occur on every actual state. Here `State` may
    include auxiliary form coefficients and `act` their contragredient action.
    The two core premises (`stable`, `excluded`) must be verified for the
    literal downstream obstruction, not assumed from raw bank density. -/
theorem orbit_exclusion
    (actual : State → Prop) (act : State → G → State) (record : State → I → K)
    (bad : State → Witness → Prop)
    (q : MvPolynomial I K) (hq : q≠0)
    (orbit : ∀ p : MvPolynomial I K, p≠0 → ∃ x g, actual x ∧ MvPolynomial.eval (record (act x g)) p ≠ 0)
    (stable : ∀ x g v, actual x → bad x v → ∃ v', bad (act x g) v')
    (excluded : ∀ x v, bad x v → MvPolynomial.eval (record x) q=0) :
    ¬ (∀ x, actual x → ∃ v, bad x v) := by
  intro h
  obtain ⟨x,g,ax,nonzero⟩ := orbit q hq
  obtain ⟨v,hv⟩ := h x ax
  obtain ⟨v',hv'⟩ := stable x g v ax hv
  exact nonzero (excluded _ _ hv')

end Record

section Subspaces
variable {K V Q I : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup Q] [Module K Q]

/-- The inverse precomposition really carries the image of each physical
    subspace exactly, not merely its dimension. -/
theorem orbit_pullback_image (F : V →ₗ[K] Q) (T : V ≃ₗ[K] V) (U : Submodule K V) :
    (U.map T.symm.toLinearMap).map (F.comp T.toLinearMap) = U.map F := by
  ext q
  constructor
  · intro h
    rcases Submodule.mem_map.mp h with ⟨v,hv,hvq⟩
    rcases Submodule.mem_map.mp hv with ⟨w,hw,rfl⟩
    exact Submodule.mem_map.mpr ⟨w,hw,by simpa using hvq⟩
  · intro h
    rcases Submodule.mem_map.mp h with ⟨w,hw,rfl⟩
    exact Submodule.mem_map.mpr ⟨T.symm w,Submodule.mem_map.mpr ⟨w,hw,rfl⟩,by simp⟩

/-- Preserving the genuine arm as a subspace forces its inverse preservation
    too, so every transported witness remains inside the same physical arm. -/
theorem orbit_pullback_arm (T : V ≃ₗ[K] V) (D U : Submodule K V)
    (preserve : D.map T.toLinearMap = D) (inside : U ≤ D) :
    U.map T.symm.toLinearMap ≤ D := by
  have back : D.map T.symm.toLinearMap = D := by
    calc
      D.map T.symm.toLinearMap = (D.map T.toLinearMap).map T.symm.toLinearMap := by rw [preserve]
      _ = D := by
        ext v
        constructor
        · intro h
          rcases Submodule.mem_map.mp h with ⟨w,hw,hwv⟩
          rcases Submodule.mem_map.mp hw with ⟨x,hx,rfl⟩
          have e : x=v := by simpa using hwv
          rwa [←e]
        · intro h
          exact Submodule.mem_map.mpr ⟨T v,Submodule.mem_map.mpr ⟨v,h,rfl⟩,by simp⟩
  rw [←back]
  exact Submodule.map_mono inside

theorem orbit_pullback_sum (T : V ≃ₗ[K] V) (U : I → Submodule K V) :
    (⨆ i, (U i).map T.symm.toLinearMap) = (⨆ i, U i).map T.symm.toLinearMap := by
  rw [Submodule.map_iSup]

/-- A genuine shared cell fixed by precomposition retains the exact image. -/
theorem orbit_fixed_cell (F : V →ₗ[K] Q) (T : V ≃ₗ[K] V) (v : V) (fix : T v=v) :
    (F.comp T.toLinearMap) v = F v := by simp [fix]

/-- The contragredient transport of a form preserves the pairing. -/
theorem orbit_form_pairing (ell : V →ₗ[K] K) (T : V ≃ₗ[K] V) (v : V) :
    (ell.comp T.toLinearMap) (T.symm v) = ell v := by simp

end Subspaces

#print axioms orbit_exclusion
#print axioms orbit_pullback_image
#print axioms orbit_pullback_arm
#print axioms orbit_pullback_sum
#print axioms orbit_fixed_cell
#print axioms orbit_form_pairing
end RectangularH3.FBOriginalV24
