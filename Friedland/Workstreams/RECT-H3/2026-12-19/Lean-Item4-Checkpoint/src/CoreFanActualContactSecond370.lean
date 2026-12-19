import CoreFanActualContactQuotient370

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module
noncomputable section

/-- A positive true contact intersection (not an ambient fake contact plane)
supplies the needed second independent third preimage when c>L. -/
theorem actual_contact_second_preimage370 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hf : literalJac293 (literalMarkOf294 (x ∘ e)) *ᵥ (fun i => eval x (f i)) = 0)
    (i : Fin r) (x₀ : Fin a) (y₀ : Fin b)
    (hx : (literalMarkOf294 (x ∘ e)).x i x₀ ≠ 0)
    (hy : (literalMarkOf294 (x ∘ e)).y i y₀ ≠ 0) (hc : L a b < c)
    (hpos : let R := rawRadialSpan313 (x ∘ e)
      0 < finrank ℂ ((extendedContact308 e f x).map R.mkQ ⊓
        (rawPairTangent313 (x ∘ e) i).map R.mkQ : Submodule ℂ _)) :
    2 ≤ finrank ℂ (ker (fixedPairMatrix364 (literalMarkOf294 (x ∘ e)) i *
      slices293 (fun p => eval x (f p))).mulVecLin) := by
  let u := x ∘ e
  let m := literalMarkOf294 u
  let T := slices293 (fun p => eval x (f p))
  let R := rawRadialSpan313 u
  let X := (literalPairMatrix362 m i).mulVecLin
  let U := (range X).map R.mkQ
  let S := (extendedContact308 e f x).map R.mkQ
  have hp : literalMarkPack294 m = u := by
    funext ⟨j,k⟩
    rcases k with k | (k|k) <;> rfl
  have hU : range X = rawPairTangent313 u i := by
    unfold X literalPairMatrix362 rawPairTangent313
    rw [hp]
  have hS := fan_actual_contact_support322 e f x hf
  have hR : R ≤ ker T.transpose.mulVecLin := (fan_actual_contact_contains_radial320 e f x).trans hS
  let A := R.liftQ T.transpose.mulVecLin hR
  have hAU : S ⊓ U ≤ (ker (A.domRestrict U)).map U.subtype := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := hv.1
    refine ⟨⟨R.mkQ w,hv.2⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    change A (R.mkQ w) = 0
    exact LinearMap.mem_ker.mp (hS hw)
  have hpos' : 0 < finrank ℂ ↥(S ⊓ U) := by
    change 0 < finrank ℂ ↥((extendedContact308 e f x).map R.mkQ ⊓ (range X).map R.mkQ)
    rw [hU]
    exact hpos
  have hker : 0 < finrank ℂ (ker (A.domRestrict U)) := by
    exact hpos'.trans_le ((Submodule.finrank_mono hAU).trans
      (Submodule.finrank_map_le _ _))
  have hdim : finrank ℂ U ≤ L a b := by
    change finrank ℂ ((range X).map R.mkQ) ≤ L a b
    rw [hU]
    exact fan_quotient_pair_tangent_le316 u i x₀ y₀ hx hy
  have hq := (A.domRestrict U).finrank_range_add_finrank_ker
  have hAR : range (A.domRestrict U) = range (T.transpose.mulVecLin.comp X) := by
    apply le_antisymm
    · rintro _ ⟨⟨w,hw⟩,rfl⟩
      obtain ⟨_,⟨z,rfl⟩,rfl⟩ := hw
      exact ⟨z,rfl⟩
    · rintro _ ⟨z,rfl⟩
      exact ⟨⟨R.mkQ (X z),⟨X z,⟨z,rfl⟩,rfl⟩⟩,rfl⟩
  rw [hAR] at hq
  have ht : (fixedPairMatrix364 m i * T).transpose = T.transpose * literalPairMatrix362 m i := by
    rw [Matrix.transpose_mul]
    simp [fixedPairMatrix364,literalPairMatrix362]
  let M := fixedPairMatrix364 m i * T
  have hr : M.rank = finrank ℂ (range (T.transpose.mulVecLin.comp X)) := by
    rw [← Matrix.rank_transpose]
    change (fixedPairMatrix364 m i * T).transpose.rank = _
    rw [ht]
    unfold X
    rw [Matrix.rank,Matrix.mulVecLin_mul]
  have hN := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + finrank ℂ (ker M.mulVecLin) = _ at hN
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hr] at hN
  change 2 ≤ finrank ℂ (ker M.mulVecLin)
  omega

#print axioms actual_contact_second_preimage370
end
end RectangularH3.FortyEight.SmallWide
