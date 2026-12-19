import CoreFanActualNativeOmission491
import CoreFanPhysicalTangentExact347

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

/-- The native local contact rank fits the true radial quotient of the
marked tangent. The remaining tangent width is exact, not estimated. -/
theorem actual_contact_width_slack527 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (i : Fin r) (p : Fin a) (q : Fin b)
    (hp : (literalMarkOf294 (x ∘ inc)).x i p≠0)
    (hq : (literalMarkOf294 (x ∘ inc)).y i q≠0)
    (hR : rawRadialSpan313 (x ∘ inc) ⊓ rawPairTangent313 (x ∘ inc) i =
      ℂ ∙ literalRadial302 (x ∘ inc) i) :
    let u := x ∘ inc
    let R := rawRadialSpan313 u
    let S := extendedContact308 inc f x
    let T := rawPairTangent313 u i
    let B := actualContactPlane449 (literalMarkOf294 u)
      (slices293 (fun p => eval x (f p))) S R
    finrank ℂ (B i)+finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype))≤L a b := by
  dsimp only
  let u := x ∘ inc
  let R := rawRadialSpan313 u
  let S := extendedContact308 inc f x
  let T := rawPairTangent313 u i
  let V := S.map R.mkQ
  let m := literalMarkOf294 u
  let G := slices293 (fun p => eval x (f p))
  let B := actualContactPlane449 m G S R
  have hu : literalMarkPack294 m=u := by
    funext ⟨j,k⟩
    rcases k with k | (k|k) <;> rfl
  have hTZ : contactImageLabel449 m G i≤T := by
    rintro _ ⟨v,hv,rfl⟩
    change (literalPairMatrix362 m i).mulVecLin v.1 ∈ T
    rw [literalPairMatrix362,hu]
    exact ⟨v.1,rfl⟩
  have hSub : (B i).map V.subtype≤V ⊓ T.map R.mkQ := by
    apply le_inf
    · exact Submodule.map_subtype_le (p:=V) (B i)
    · have he : (B i).map V.subtype=V ⊓ (contactImageLabel449 m G i).map R.mkQ := by
        unfold B actualContactPlane449
        rw [Submodule.map_comap_subtype]
      exact he.le.trans (inf_le_right.trans (Submodule.map_mono hTZ))
  have hBm : finrank ℂ (B i)≤finrank ℂ ↥(V ⊓ T.map R.mkQ) :=
    (Submodule.equivMapOfInjective V.subtype V.subtype_injective (B i)).finrank_eq.le.trans
      (Submodule.finrank_mono hSub)
  have ht := fan_contact_intersection_of_width315 V (T.map R.mkQ)
  have hqT : finrank ℂ (T.map R.mkQ)=L a b := physical_literal_tangent_exact347 u i p q hp hq hR
  rw [hqT] at ht
  change finrank ℂ (B i)+finrank ℂ (range (V.mkQ.comp (T.map R.mkQ).subtype))≤L a b
  omega

#print axioms actual_contact_width_slack527
end
end RectangularH3.FortyEight.SmallWide
