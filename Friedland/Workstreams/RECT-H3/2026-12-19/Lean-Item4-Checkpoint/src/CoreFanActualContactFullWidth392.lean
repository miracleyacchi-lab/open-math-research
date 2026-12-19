import CoreFanActualContactFull391

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module

theorem actual_contact_full_flag_width392 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (i : Fin r)
    (hG : Function.Injective (slices293 (fun p => eval x (f p))).mulVecLin)
    (hS : range ((dotProductEquiv ℂ (Fin a × Fin b)).toLinearMap.comp
      (slices293 (fun p => eval x (f p))).mulVecLin) = (extendedContact308 e f x).dualAnnihilator) :
    let u := x ∘ e
    let R := rawRadialSpan313 u
    let S := (extendedContact308 e f x).map R.mkQ
    let U := (rawPairTangent313 u i).map R.mkQ
    let G := slices293 (fun p => eval x (f p))
    finrank ℂ (ker (fixedPairMatrix364 (literalMarkOf294 u) i * G).mulVecLin) +
      finrank ℂ (range (S.mkQ.comp U.subtype)) = G.rank := by
  dsimp only
  let u := x ∘ e
  let R := rawRadialSpan313 u
  let A := extendedContact308 e f x
  let B := rawPairTangent313 u i
  let G := slices293 (fun p => eval x (f p))
  let Z := A.dualAnnihilator
  let d := dotProductEquiv ℂ (Fin a × Fin b)
  have hX : range (literalPairMatrix362 (literalMarkOf294 u) i).mulVecLin = B := by
    have hu : literalMarkPack294 (literalMarkOf294 u) = u := by
      funext ⟨j,k⟩
      rcases k with k | (k|k) <;> rfl
    unfold literalPairMatrix362 B rawPairTangent313
    rw [hu]
  have hD := actual_contact_full_flag_dimension391 (literalMarkOf294 u) G A hG hS i
  rw [hX] at hD
  have hZ : Z ≤ R.dualAnnihilator :=
    Submodule.dualAnnihilator_anti (fan_actual_contact_contains_radial320 e f x)
  have he : Z ⊓ (R ⊔ B).dualAnnihilator = Z ⊓ B.dualAnnihilator := by
    rw [Submodule.dualAnnihilator_sup_eq,← inf_assoc,inf_eq_left.mpr hZ]
  have hw := fan_actual_flag_readout320 e f x i
  dsimp only at hw
  change finrank ℂ ↥(Z ⊓ (R ⊔ B).dualAnnihilator) + _ = finrank ℂ Z at hw
  rw [he,← hD] at hw
  have hr : finrank ℂ Z = G.rank := by
    change range (d.toLinearMap.comp G.mulVecLin) = Z at hS
    rw [← hS,LinearMap.range_comp]
    exact d.finrank_map_eq _
  rwa [hr] at hw

#print axioms actual_contact_full_flag_width392
end RectangularH3.FortyEight.SmallWide
