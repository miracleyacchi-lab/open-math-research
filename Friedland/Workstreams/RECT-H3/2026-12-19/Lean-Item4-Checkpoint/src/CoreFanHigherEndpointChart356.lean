import CoreFanHigherProjection215
import CoreFanHigherEndpointRead217
import Mathlib.Data.Complex.Basic

/-! Every proposed endpoint whose residual projection is onto has a probe
in the exact affine endpoint coordinates used by HIGHER. This is a probe,
not necessarily a simple-spectrum point; it shows that a polynomial guard
nonzero on this unchanged endpoint image cannot pull back identically. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section

theorem higher_endpoint_probe356 {m d : ℕ} {D : Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (F L : HigherV216 ℂ d →ₗ[ℂ] ((Fin m → HigherV216 ℂ d) × D))
    (hF : Function.Surjective (higherProjection211 F))
    (hL : Function.Surjective (higherProjection211 L))
    (E : Fin m → HigherV216 ℂ d ≃ₗ[ℂ] HigherV216 ℂ d) :
    ∃ (e : HigherV216 ℂ d ≃ₗ[ℂ] HigherV216 ℂ d)
      (pt : HigherEndpointIndex210 (Fin m) d → ℂ),
      LinearMap.range (L.comp e.toLinearMap) = LinearMap.range L ∧
      ∀ v, (L.comp e.toLinearMap) v =
        ((fun i => E i ((Matrix.of (fun a b => pt (i,a,b))).toLin' v)),(F v).2) := by
  obtain ⟨e,he⟩ := higherNormalizeProjection215 (higherProjection211 F)
    (higherProjection211 L) hF hL
  let B (i : Fin m) := (E i).symm.toLinearMap.comp ((higherBlock211 L i).comp e.toLinearMap)
  let pt : HigherEndpointIndex210 (Fin m) d → ℂ :=
    fun j => LinearMap.toMatrix' (B j.1) j.2.1 j.2.2
  refine ⟨e,pt,higherNormalizedImage215 L e,fun v => ?_⟩
  apply Prod.ext
  · funext i
    have hM : (Matrix.of (fun a b => pt (i,a,b))) = LinearMap.toMatrix' (B i) := rfl
    change (L (e v)).1 i = E i ((Matrix.of (fun a b => pt (i,a,b))).toLin' v)
    rw [hM,Matrix.toLin'_toMatrix']
    change (L (e v)).1 i = E i ((E i).symm ((L (e v)).1 i))
    exact (LinearEquiv.apply_symm_apply (E i) _).symm
  · exact DFunLike.congr_fun he v

#print axioms higher_endpoint_probe356
end
end RectangularH3.FortyEight.SmallWide
