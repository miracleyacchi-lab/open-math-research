import CoreFanWeightedActualPrefix438

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
open scoped Matrix BigOperators
noncomputable section
variable {a b c k : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
local notation "rr" => expected a b c
local notation "A" => Arm293 a b c rr
local notation "V" => (Fin a × Fin b → ℂ)

theorem fan_weighted_actual_prefixes439 (s : Strict a b c)
    (hE : L a b≤deficit a b c) (e : I ⊕ J ≃ Fiber293 a b c)
    (hD : fanRawPolyDen307 (r:=rr) e≠0)
    {B : Type} [Fintype B] (pref : B → Finset (Fin rr))
    (ha : ∀ i, (pref i).card≤a) (hk : ∀ i, (pref i).card≤k)
    (hcap : ∀ i, a+(pref i).card≤rr) (hk0 : 0<k) (hkb : k≤b)
    (good : (A ⊕ J → ℂ) → Prop) (hg : Generic good)
    (hwidth : ∀ u, good u → ∀ i,
      let R := rawRadialSpan313 (u ∘ Sum.inl)
      let C := extendedContact308 Sum.inl (fanRawWord307 e) u
      let T := rawPairTangent313 (u ∘ Sum.inl) i
      L a b - finrank ℂ (range ((C.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) ≤ b-k) :
    Generic (fun z : A ⊕ J → ℂ => ∀ i : B,
      let U := pref i
      let f := fanRawWord307 (r:=rr) e
      let R := rawRadialSpan313 (z ∘ Sum.inl)
      let J₀ (i : ↥U) := range ((fanWeightedLocalImage430 (z ∘ Sum.inl) i.val).domRestrict
        (ker ((extendedBorder308 Sum.inl f i.val).map (eval z)).mulVecLin))
      good z ∧ eval z (fanRawPolyDen307 e)≠0 ∧
      ((literalJac293 (literalMarkOf294 (z ∘ Sum.inl)))*ᵥ(fun p => eval z (f p))=0 →
      ∀ G : Module.Dual ℂ V, G≠0 →
        G∈(extendedContact308 Sum.inl f z).dualAnnihilator →
        (∀ i : ↥U, G∈(range ((extendedPair308 (c:=c) Sum.inl i.val).map (eval z)).mulVecLin).dualAnnihilator) →
        (∑ i, finrank ℂ (J₀ i)) ≤
          finrank ℂ ↥((filteredContactSpace461 (fun p => C (eval z (f p))) (z ∘ Sum.inl) U).map R.mkQ))) := by
  exact generic_forall (fun i =>
    fan_weighted_actual_prefix438 s hE e hD (pref i) (ha i) (hk i) (hcap i) hk0 hkb good hg hwidth)

#print axioms fan_weighted_actual_prefixes439
end
end RectangularH3.FortyEight.SmallWide
