import CoreFanLowChartBudget313
import CoreFanLowTransverseRaw312

/-! Reduce the actual Gram second-arm handoff to the physical contact
dimension in the original radial quotient. The first- and second-arm
nonvanishing conditions are supplied by an explicit common open. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section
variable {a b c r : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "A" => Arm293 a b c r

theorem fan_low_transverse_of_quotient314 (hb : b ≤ r) (n m : ℕ) (hsize : n+m+1 ≤ b)
    (e : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) e ≠ 0)
    (x₀ : Fin a) (y₀ : Fin b)
    (good : (A ⊕ J → ℂ) → Prop) (hg : Generic good)
    (hcontact : ∀ u, good u → ∀ i,
      let R := rawRadialSpan313 (u ∘ Sum.inl)
      let S := extendedContact308 Sum.inl (fanRawWord307 e) u
      let T := rawPairTangent313 (u ∘ Sum.inl) i
      finrank ℂ ↥(S.map R.mkQ ⊓ T.map R.mkQ) ≤ m)
    (hradial : Generic (fun u : A ⊕ J → ℂ => ∀ i,
      finrank ℂ ↥(rawRadialSpan313 (u ∘ Sum.inl) ⊓ rawPairTangent313 (u ∘ Sum.inl) i) ≤ 1)) :
    ∃ d : Fin r → ℕ, ∃ Q : ∀ i, Matrix (Fin (d i)) (Fin b) (MvPolynomial (A ⊕ J) ℂ),
      Generic (fun u => (good u ∧ eval u (fanRawPolyDen307 e) ≠ 0) ∧ ∀ i,
        ker ((Q i).map (eval u)).mulVecLin = extendedLow309 Sum.inl (fanRawWord307 e) u i ∧
        ∀ t : Fin n ↪ {j : Fin r // j ≠ i},
          LinearIndependent ℂ (fun q => ((Q i).map (eval u)).mulVecLin
            ((literalMarkOf294 (u ∘ Sum.inl)).y (t q).val))) := by
  let augment (u : A ⊕ J → ℂ) := good u ∧
    (∀ i, finrank ℂ ↥(rawRadialSpan313 (u ∘ Sum.inl) ⊓ rawPairTangent313 (u ∘ Sum.inl) i) ≤ 1) ∧
    ∀ i, (literalMarkOf294 (u ∘ Sum.inl)).x i x₀ ≠ 0 ∧
      (literalMarkOf294 (u ∘ Sum.inl)).y i y₀ ≠ 0
  have ha : Generic augment := hg.and (hradial.and (fan_nonzero_pair_open313 Sum.inl x₀ y₀))
  have hsmall (u : A ⊕ J → ℂ) (hu : augment u) (i : Fin r) :
      n + finrank ℂ (extendedLow309 Sum.inl (fanRawWord307 e) u i) ≤ b := by
    simpa only [Fintype.card_fin] using
      fan_extended_low_dimension313 Sum.inl (fanRawWord307 e) u i x₀ y₀
        (hu.2.2 i).1 (hu.2.2 i).2 hsize (hu.2.1 i) (hcontact u hu.1 i)
  obtain ⟨d,Q,hQ⟩ := literal_low_raw_transverse312 hb n e augment ha hD hsmall
  exact ⟨d,Q,hQ.mono fun _ h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩⟩

#print axioms fan_low_transverse_of_quotient314
end
end RectangularH3.FortyEight.SmallWide
