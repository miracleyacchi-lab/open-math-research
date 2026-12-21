import HigherActualInitialCoreLabels1226

namespace RectangularH3.LowDeficit
open LinearMap

/-- A marked target with the original fixed P is exactly at the end of the
two literal owner-block changes. The changes are endomorphisms of the
same Y; no independently sampled copy of the projection is introduced. -/
theorem higher_actual_same_p_block_readback1248
    {Y V1 V2 D : Type*}
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V1] [Module ℂ V1]
    [AddCommGroup V2] [Module ℂ V2] [AddCommGroup D] [Module ℂ D]
    (F1 : Y ≃ₗ[ℂ] V1) (F2 : Y ≃ₗ[ℂ] V2)
    (P : Y →ₗ[ℂ] D) (H1 : Y →ₗ[ℂ] V1) (H2 : Y →ₗ[ℂ] V2)
    (T : Y →ₗ[ℂ] V1 × V2 × D)
    (hT : ∀ y, (T y).2.2 = P y) :
    let L : Y →ₗ[ℂ] V1 × V2 × D := F1.toLinearMap.prod 0
    let R : Y →ₗ[ℂ] V1 × V2 × D := (0 : Y →ₗ[ℂ] V1).prod (F2.toLinearMap.prod 0)
    let root := H1.prod (H2.prod P)
    ∃ A B : Module.End ℂ Y, T = root + L.comp A + R.comp B := by
  dsimp only
  let A := F1.symm.toLinearMap.comp (((LinearMap.fst ℂ V1 (V2 × D)).comp T) - H1)
  let B := F2.symm.toLinearMap.comp (((LinearMap.fst ℂ V2 D).comp
    ((LinearMap.snd ℂ V1 (V2 × D)).comp T)) - H2)
  refine ⟨A,B,?_⟩
  apply LinearMap.ext
  intro y
  have ha : F1 (A y) = (T y).1 - H1 y := F1.apply_symm_apply _
  have hb : F2 (B y) = (T y).2.1 - H2 y := F2.apply_symm_apply _
  change T y = ((H1 y,H2 y,P y) + (F1 (A y),0,0)) + (0,F2 (B y),0)
  rw [ha,hb]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [add_sub_cancel]
  · simp [add_sub_cancel]
  · simpa using hT y

#print axioms higher_actual_same_p_block_readback1248
end RectangularH3.LowDeficit
