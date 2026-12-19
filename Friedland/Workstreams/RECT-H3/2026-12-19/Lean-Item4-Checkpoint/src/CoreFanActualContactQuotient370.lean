import CoreFanActualContactStationary370

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

private theorem quotient_inf_of_contains_radials370 {V : Type*}
    [AddCommGroup V] [Module ℂ V] (R K U : Submodule ℂ V)
    (hR : R ≤ K) :
    (K ⊓ U).map R.mkQ = K.map R.mkQ ⊓ U.map R.mkQ := by
  rw [inf_comm (K.map R.mkQ),Submodule.map_inf_eq_map_inf_comap,
    Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hR,inf_comm U]

theorem actual_tangency_eq_contact_test370 {a b c r : ℕ}
    (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (i : Fin r) :
    (ker (literalBorderFirst365 m T i)).map (literalPairMatrix362 m i).mulVecLin =
      ker T.transpose.mulVecLin ⊓ range (literalPairMatrix362 m i).mulVecLin := by
  let X := (literalPairMatrix362 m i).mulVecLin
  have h (v : PairArm300 a b → ℂ) :
      v ∈ ker (literalBorderFirst365 m T i) ↔ X v ∈ ker T.transpose.mulVecLin := by
    simp only [LinearMap.mem_ker,literalBorderFirst365,LinearMap.comp_apply,
      LinearEquiv.coe_coe,X]
    rw [← (dotProductEquiv ℂ (Fin c)).map_zero]
    exact (dotProductEquiv ℂ (Fin c)).injective.eq_iff
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨(h v).mp hv,⟨v,rfl⟩⟩
  · rintro _ ⟨hk,⟨v,rfl⟩⟩
    exact ⟨v,(h v).mpr hk,rfl⟩

theorem actual_contact_radial_quotient370 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hf : literalJac293 (literalMarkOf294 (x ∘ e)) *ᵥ (fun i => eval x (f i)) = 0)
    (hsat :
      let m := literalMarkOf294 (x ∘ e)
      let T := slices293 (fun i => eval x (f i))
      stationaryRadials368 m ⊔ stationaryContactSum368 m T =
        stationaryRadials368 m ⊔ stationaryTangencySum368 m T) :
    let R := rawRadialSpan313 (x ∘ e)
    let K := ker (slices293 (fun i => eval x (f i))).transpose.mulVecLin
    let S := (extendedContact308 e f x).map R.mkQ
    let U := fun i : Fin r => (rawPairTangent313 (x ∘ e) i).map R.mkQ
    S = (⨆ i, K.map R.mkQ ⊓ U i) ∧ ∀ i, S ⊓ U i = K.map R.mkQ ⊓ U i := by
  dsimp only at hsat ⊢
  let u := x ∘ e
  let m := literalMarkOf294 u
  let T := slices293 (fun i => eval x (f i))
  let R := rawRadialSpan313 u
  let K := ker T.transpose.mulVecLin
  let S := (extendedContact308 e f x).map R.mkQ
  let U := fun i : Fin r => (rawPairTangent313 u i).map R.mkQ
  have hU : literalMarkPack294 m = u := by
    funext ⟨i,s⟩
    rcases s with s | (s|s) <;> rfl
  have hR : R = stationaryRadials368 m := rfl
  have hRK : R ≤ K := (fan_actual_contact_contains_radial320 e f x).trans
    (fan_actual_contact_support322 e f x hf)
  have hX (i : Fin r) : range (literalPairMatrix362 m i).mulVecLin = rawPairTangent313 u i := by
    unfold literalPairMatrix362 rawPairTangent313
    rw [hU]
  have hB (i : Fin r) :
      ((ker (literalBorderFirst365 m T i)).map (literalPairMatrix362 m i).mulVecLin).map R.mkQ =
        K.map R.mkQ ⊓ U i := by
    rw [actual_tangency_eq_contact_test370,hX]
    exact quotient_inf_of_contains_radials370 R K _ hRK
  have hs : S = (⨆ i, K.map R.mkQ ⊓ U i) := by
    change (extendedContact308 e f x).map R.mkQ = _
    rw [actual_contact_stationary370,hsat,← hR,Submodule.map_sup,
      show R.map R.mkQ = ⊥ by simp,bot_sup_eq,stationaryTangencySum368,Submodule.map_iSup]
    exact iSup_congr hB
  change S = _ ∧ ∀ i, S ⊓ U i = _
  refine ⟨hs, fun i => le_antisymm (inf_le_inf_right _ ?_) (le_inf ?_ inf_le_right)⟩
  · exact Submodule.map_mono (fan_actual_contact_support322 e f x hf)
  · rw [hs]
    exact le_iSup (fun i => K.map R.mkQ ⊓ U i) i

#print axioms actual_contact_radial_quotient370
end
end RectangularH3.FortyEight.SmallWide
