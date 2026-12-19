import CoreFanNativeShortPrefix499

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
open scoped BigOperators
noncomputable section
variable {a b c k : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
local notation "rr" => expected a b c
local notation "A" => Arm293 a b c rr

theorem fan_native_short_prefix_generic500 (s : Strict a b c)
    (hE : L a b≤deficit a b c) (e : I ⊕ J ≃ Fiber293 a b c)
    (hD : fanRawPolyDen307 (r:=rr) e≠0)
    (hRank : ∀ u : A → ℂ, ((literalJacPoly294 a b c rr).map (eval u)).rank ≤ Fintype.card I)
    {D : Type} [Fintype D] (pref : D → Finset (Fin rr))
    (ha : ∀ i, (pref i).card≤a) (hk : ∀ i, (pref i).card≤k)
    (hcap : ∀ i, a+(pref i).card≤rr) (hk0 : 0<k) (hkb : k≤b)
    (good : (A ⊕ J → ℂ) → Prop) (hg : Generic good)
    (hwidth : ∀ u, good u → ∀ i,
      let R := rawRadialSpan313 (u ∘ Sum.inl)
      let C := extendedContact308 Sum.inl (fanRawWord307 e) u
      let T := rawPairTangent313 (u ∘ Sum.inl) i
      L a b - finrank ℂ (range ((C.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) ≤ b-k) :
    Generic (fun z : A ⊕ J → ℂ =>
      let f := fanRawWord307 (r:=rr) e
      let R := rawRadialSpan313 (z ∘ Sum.inl)
      let S := extendedContact308 Sum.inl f z
      let m := literalMarkOf294 (z ∘ Sum.inl)
      let T := slices293 (fun p => eval z (f p))
      let B := actualContactPlane449 m T S R
      ∀ i : D, ∀ t : ℕ, actualCoefficient460 Sum.inl f z (pref i) ≠ ⊥ →
        (∀ j : pref i, t≤finrank ℂ (B j.val)) →
        (pref i).card*t ≤ finrank ℂ ↥(⨆ j : pref i, B j.val)) := by
  apply (fan_weighted_actual_prefixes439 s hE e hD pref ha hk hcap hk0 hkb good hg hwidth).mono
  intro z hz
  dsimp only
  intro i t hPos hdim
  have hJac := fan_raw_word_literal_kernel307 e z (hRank (z ∘ Sum.inl)) (hz i).2.1
  rw [eval_literalJac294] at hJac
  obtain ⟨G,hG,hS,hPairs⟩ := actual_prefix_common_form499 Sum.inl (fanRawWord307 (r:=rr) e) z (pref i) hPos
  obtain ⟨hLocal,hTotal⟩ := actual_native_prefix_read499 Sum.inl (fanRawWord307 (r:=rr) e) z (pref i)
  have hLower := (hz i).2.2 hJac G hG hS hPairs
  dsimp only at hLocal hTotal
  rw [hTotal]
  refine le_trans ?_ hLower
  calc
    (pref i).card*t = ∑ j : pref i, t := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => (hdim j).trans_eq (hLocal j)

#print axioms fan_native_short_prefix_generic500
end
end RectangularH3.FortyEight.SmallWide
