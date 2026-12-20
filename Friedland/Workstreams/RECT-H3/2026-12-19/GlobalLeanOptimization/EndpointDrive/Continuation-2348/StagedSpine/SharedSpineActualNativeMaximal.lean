import SharedSpineNativeNormalReverse

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- Global comparison of actual raw normal rank gives exactly the
native hmax premise at the selected original raw point and chart. -/
theorem actual_native_maximal_at_same_zero_chart {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : Fin r → Fin a) (q : Fin r → Fin b)
    (hx : ∀ i, x i (p i) ≠ 0) (hy : ∀ i, y i (q i) ≠ 0)
    (N₀ : RawIndex a b c → ℂ)
    (T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ radialSpan x y)))
    (hTrank : finrank ℂ (LinearMap.range (TensorProduct.curry T)) =
         finrank ℂ (LinearMap.range (rawNormal N₀)))
    (hRaw : ∀ N : RawIndex a b c → ℂ, originalNormalMatrix x y z *ᵥ N = 0 →
      finrank ℂ (LinearMap.range (rawNormal N)) ≤ finrank ℂ (LinearMap.range (rawNormal N₀))) :
    let V (i : Fin r) := LinearMap.range
      (((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp
        (rawPairZeroChart (p i) (q i)).subtype)
    ∀ G ∈ (LinearMap.range (projectedMovingArm z (fun i => (V i).subtype))).dualAnnihilator,
      finrank ℂ (LinearMap.range (TensorProduct.curry G)) ≤
        finrank ℂ (LinearMap.range (TensorProduct.curry T)) := by
  intro V G hG
  let D (i : Fin r) := ((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp
        (rawPairZeroChart (p i) (q i)).subtype
  have hG' : G ∈ (LinearMap.range (projectedMovingArm z D)).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨u,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mp hG
    refine ⟨fun i => ⟨D i (u i), ⟨u i,rfl⟩⟩,?_⟩
    simp only [projectedMovingArm_apply,Submodule.subtype_apply]
  obtain ⟨N,hN,-,hGrank⟩ := actual_native_normal_readback_from_zero_chart x y z p q hx hy G hG'
  rw [hGrank,hTrank]
  exact hRaw N hN

#print axioms actual_native_maximal_at_same_zero_chart
end RectangularH3.SharedSpine.Literal
