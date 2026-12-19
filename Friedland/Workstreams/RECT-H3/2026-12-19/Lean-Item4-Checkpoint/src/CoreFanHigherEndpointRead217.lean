import CoreFanHigherEndpoint216
import CoreFanHigherCount216

/-! Identify the last physical marked row with the chosen endpoint
blocks, including all and only the original residual coordinates. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix Module Polynomial LinearMap
open scoped BigOperators
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
variable {D : Type} [AddCommGroup D] [Module K D]

omit [CharZero K] [IsAlgClosed K] in
theorem higherEndpointChanges_eq217 {m d : ℕ}
    (F : HigherV216 K d →ₗ[K] ((Fin m → HigherV216 K d) × D))
    (E : Fin m → HigherV216 K d ≃ₗ[K] HigherV216 K d)
    (pt : HigherEndpointIndex210 (Fin m) d → K) (i : Fin m) :
    higherEndpointChanges216 (higherEndpointOrigin216 F E) pt i.val =
      (Matrix.of (fun a b => pt (i,a,b))).toLin' -
        (E i).symm.toLinearMap.comp (higherBlock211 F i) := by
  rw [higherEndpointChanges216,dif_pos i.isLt,map_sub,higherEndpointOrigin216, Matrix.toLin'_toMatrix']

omit [CharZero K] [IsAlgClosed K] in
theorem higherEndpoints_sum217 {m d : ℕ}
    (F : HigherV216 K d →ₗ[K] ((Fin m → HigherV216 K d) × D))
    (E : Fin m → HigherV216 K d ≃ₗ[K] HigherV216 K d)
    (pt : HigherEndpointIndex210 (Fin m) d → K) (v : HigherV216 K d) :
    let A := higherEndpointChanges216 (higherEndpointOrigin216 F E) pt
    let base := higherFirstBase216 F E
    F v + (∑ j ∈ Finset.range m, base (Pi.single (higherDonor216 m j) (A j v))) =
      ((fun i => E i ((Matrix.of (fun a b => pt (i,a,b))).toLin' v)), (F v).2) := by
  classical
  intro A base
  have hc (i : Fin m) :
      base (Pi.single (higherDonor216 m i.val) (A i.val v)) =
        ((Pi.single i (E i (A i.val v)) : Fin m → HigherV216 K d),0) := by
    change higherFirstBase216 F E (Pi.single (higherDonor216 m i.val) (A i.val v)) = _
    rw [higherDonor216,dif_pos i.isLt,higherFirstBase_old216]
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  apply Prod.ext
  · funext i
    have hsum : (∑ j : Fin m,
        ((Pi.single j (E j (A j.val v)) : Fin m → HigherV216 K d), (0 : D))).1 i =
        E i (A i.val v) := by
      let L : ((Fin m → HigherV216 K d) × D) →ₗ[K] HigherV216 K d :=
        (LinearMap.proj i).comp (LinearMap.fst K _ D)
      change L (∑ j : Fin m, ((Pi.single j (E j (A j.val v)) : Fin m → HigherV216 K d), (0 : D))) = _
      rw [map_sum]
      simp [L]
    change (F v).1 i + (∑ j : Fin m,
      ((Pi.single j (E j (A j.val v)) : Fin m → HigherV216 K d),(0:D))).1 i =
      E i ((Matrix.of (fun a b => pt (i,a,b))).toLin' v)
    rw [hsum]
    change higherBlock211 F i v + E i
      (higherEndpointChanges216 (higherEndpointOrigin216 F E) pt i.val v) = _
    rw [higherEndpointChanges_eq217]
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,map_sub,
      LinearEquiv.apply_symm_apply]
    abel
  · change (F v).2 + (∑ j : Fin m,
      ((Pi.single j (E j (A j.val v)) : Fin m → HigherV216 K d),(0:D))).2 = (F v).2
    change (F v).2 + (LinearMap.snd K (Fin m → HigherV216 K d) D)
      (∑ j : Fin m, ((Pi.single j (E j (A j.val v)) : Fin m → HigherV216 K d),(0:D))) = _
    rw [map_sum]
    simp

theorem higherEndpoints_exact217 {m d : ℕ}
    (F : HigherV216 K d →ₗ[K] ((Fin m → HigherV216 K d) × D))
    (onto : Function.Surjective (higherProjection211 F))
    (inj : ∀ i, Function.Injective ((higherBlock211 F i).comp (higherProjection211 F).ker.subtype))
    (guard : MvPolynomial (HigherEndpointIndex210 (Fin m) d) K) (hg : guard ≠ 0) :
    ∃ (E : Fin m → HigherV216 K d ≃ₗ[K] HigherV216 K d)
      (pt : HigherEndpointIndex210 (Fin m) d → K),
    MvPolynomial.eval pt guard ≠ 0 ∧
    let A := higherEndpointChanges216 (higherEndpointOrigin216 F E) pt
    let base := higherFirstBase216 F E
    let rows := higherOneMarkedRows214 base none (higherDonor216 m) A m
    HigherAllProducts213 rows ∧
    ∀ v, rows (Pi.single (higherLastRow214 (none : Option (Fin m)) m) v) =
       ((fun i => E i ((Matrix.of (fun a b => pt (i,a,b))).toLin' v)), (F v).2) := by
  obtain ⟨E,pt,hpt,hRows,hEnd⟩ := higherEndpoints_products216 F onto inj guard hg
  exact ⟨E,pt,hpt,hRows,fun v => (hEnd v).trans (higherEndpoints_sum217 F E pt v)⟩

#print axioms higherEndpoints_exact217
end RectangularH3.FortyEight.SmallWide
