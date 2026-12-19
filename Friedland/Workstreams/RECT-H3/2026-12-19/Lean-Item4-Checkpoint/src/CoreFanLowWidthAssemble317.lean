import CoreFanQuotientTangent316
import CoreFanLowAssemble314

/-! Use the literal low-width predicate directly on the actual Gram
chart. The selected size is exactly k−1 other labels. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section
variable {a b c r : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "A" => Arm293 a b c r

theorem fan_low_transverse_of_width317 (hb : b ≤ r) (k : ℕ)
    (hk : 0<k) (hkb : k≤b)
    (e : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) e ≠ 0)
    (x₀ : Fin a) (y₀ : Fin b)
    (good : (A ⊕ J → ℂ) → Prop) (hg : Generic good)
    (hwidth : ∀ u, good u → ∀ i,
      let R := rawRadialSpan313 (u ∘ Sum.inl)
      let S := extendedContact308 Sum.inl (fanRawWord307 e) u
      let T := rawPairTangent313 (u ∘ Sum.inl) i
      L a b - finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) ≤ b-k)
    (hradial : Generic (fun u : A ⊕ J → ℂ => ∀ i,
      finrank ℂ ↥(rawRadialSpan313 (u ∘ Sum.inl) ⊓ rawPairTangent313 (u ∘ Sum.inl) i) ≤ 1)) :
    ∃ d : Fin r → ℕ, ∃ Q : ∀ i, Matrix (Fin (d i)) (Fin b) (MvPolynomial (A ⊕ J) ℂ),
      Generic (fun u => (good u ∧ eval u (fanRawPolyDen307 e) ≠ 0) ∧ ∀ i,
        ker ((Q i).map (eval u)).mulVecLin = extendedLow309 Sum.inl (fanRawWord307 e) u i ∧
        ∀ t : Fin (k-1) ↪ {j : Fin r // j ≠ i},
          LinearIndependent ℂ (fun q => ((Q i).map (eval u)).mulVecLin
            ((literalMarkOf294 (u ∘ Sum.inl)).y (t q).val))) := by
  let good' (u : A ⊕ J → ℂ) := good u ∧ ∀ i,
    (literalMarkOf294 (u ∘ Sum.inl)).x i x₀ ≠ 0 ∧
    (literalMarkOf294 (u ∘ Sum.inl)).y i y₀ ≠ 0
  have hg' : Generic good' := hg.and (fan_nonzero_pair_open313 Sum.inl x₀ y₀)
  have hs : (k-1)+(b-k)+1 ≤ b := by omega
  have hc (u : A ⊕ J → ℂ) (hu : good' u) (i : Fin r) :
      let R := rawRadialSpan313 (u ∘ Sum.inl)
      let S := extendedContact308 Sum.inl (fanRawWord307 e) u
      let T := rawPairTangent313 (u ∘ Sum.inl) i
      finrank ℂ ↥(S.map R.mkQ ⊓ T.map R.mkQ) ≤ b-k := by
    let R := rawRadialSpan313 (u ∘ Sum.inl)
    let S := extendedContact308 Sum.inl (fanRawWord307 e) u
    let T := rawPairTangent313 (u ∘ Sum.inl) i
    change finrank ℂ ↥(S.map R.mkQ ⊓ T.map R.mkQ) ≤ b-k
    have he := fan_quotient_low_width316 (u ∘ Sum.inl) i x₀ y₀ (hu.2 i).1 (hu.2 i).2
      S hk hkb (w:=finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)))
      rfl (hwidth u hu.1 i)
    change (k-1) + finrank ℂ ↥(S.map R.mkQ ⊓ T.map R.mkQ) + 1 ≤ b at he
    omega
  obtain ⟨d,Q,hQ⟩ :=
    fan_low_transverse_of_quotient314 hb (k-1) (b-k) hs e hD x₀ y₀ good' hg' hc hradial
  exact ⟨d,Q,hQ.mono fun _ h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩⟩

#print axioms fan_low_transverse_of_width317
end
end RectangularH3.FortyEight.SmallWide
