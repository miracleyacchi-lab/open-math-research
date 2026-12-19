import CoreFanPhysicalGaugeJet370

/-! A simultaneous family of genuine private source-basis arcs, not
possibly singular formal perturbations. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module Filter
open scoped Topology Matrix
noncomputable section
variable {U B : Type*} [Finite U] [Fintype B] [DecidableEq B]

theorem physical_private_row_arcs383 (d : U → Matrix B B ℂ) :
    ∃ A : ℂ → U → (B → ℂ) ≃ₗ[ℂ] (B → ℂ),
      ∀ᶠ t : ℂ in 𝓝 0, ∀ u,
        (A t u).toLinearMap = (1+t • d u : Matrix B B ℂ).mulVecLin := by
  classical
  let M (t : ℂ) (u : U) : (B → ℂ) →ₗ[ℂ] (B → ℂ) := (1+t • d u : Matrix B B ℂ).mulVecLin
  let A (t : ℂ) (u : U) : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) :=
    if h : Function.Bijective (M t u) then LinearEquiv.ofBijective (M t u) h else LinearEquiv.refl ℂ _
  refine ⟨A,?_⟩
  apply Filter.eventually_all.mpr
  intro u
  filter_upwards [physical_gauge_record_same_ker370 (LinearMap.id : (B → ℂ) →ₗ[ℂ] (B → ℂ))
    (d u)] with t h
  have hm : ker (M t u) = ⊥ := by
    simpa [physicalGaugeRecord370,M] using h
  have hinj := LinearMap.ker_eq_bot.mp hm
  have hbij : Function.Bijective (M t u) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  change (A t u).toLinearMap = M t u
  unfold A
  rw [dif_pos hbij]
  rfl

#print axioms physical_private_row_arcs383
end
end RectangularH3.FortyEight.SmallWide
