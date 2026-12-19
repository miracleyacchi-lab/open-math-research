import CoreFanNativeMarkedShort501
import CoreFanNativeShortPrefixGeneric500
import CoreFanCriticalContactBudget489
import CoreFanNativeWeightedLower498

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
open scoped BigOperators Nat
noncomputable section
variable {a b c k : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
local notation "rr" => expected a b c
local notation "A" => Arm293 a b c rr


local notation "n₀" => (deficit a b c ⌈/⌉ (b-1))

theorem fan_native_weighted_lower_assembled503 (s : Strict a b c) (hc : L a b<c)
    (hE : L a b≤deficit a b c) (e : I ⊕ J ≃ Fiber293 a b c)
    (hD : fanRawPolyDen307 (r:=rr) e≠0)
    (hRank : ∀ u : A → ℂ, ((literalJacPoly294 a b c rr).map (eval u)).rank ≤ Fintype.card I)
    (hk : n₀≤k+1) (hk0 : 0<k) (hkb : k≤b)
    (good : (A ⊕ J → ℂ) → Prop) (hg : Generic good)
    (hwidth : ∀ u, good u → ∀ i,
      let R := rawRadialSpan313 (u ∘ Sum.inl)
      let C := extendedContact308 Sum.inl (fanRawWord307 e) u
      let T := rawPairTangent313 (u ∘ Sum.inl) i
      L a b - finrank ℂ (range ((C.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) ≤ b-k) :

    Generic (fun z : A ⊕ J → ℂ =>
      let f := fanRawWord307 (r:=rr) e
      let u := z ∘ Sum.inl
      let R := rawRadialSpan313 u
      let S := extendedContact308 Sum.inl f z
      let m := literalMarkOf294 u
      let T := slices293 (fun p => eval z (f p))
      let B := actualContactPlane449 m T S R
      let Z := actualCoefficient460 Sum.inl f z
      let P := originalMarkedPrefix488 rr
      LinearIndependent ℂ (literalRadial302 u) →
      ∀ w g t : ℕ, finrank ℂ (Z (P 0))=w+g → finrank ℂ (Z (P 1))=g →
      (∀ j, t≤finrank ℂ (B j)) →
        g*finrank ℂ (S.map R.mkQ)+g*t≤
          finrank ℂ (labelledContactTensor403 (fun j => Z {j}) B)) := by
  apply ((fan_native_marked_short501 s hc hE e hD hRank hk hk0 hkb good hg hwidth).and
    (actual_native_weighted_lower498 s hc e hD)).mono
  intro z hz
  dsimp only
  intro hInd w g t hw hG ht
  exact hz.2 hInd w g t hw hG (hz.1 t ht)

#print axioms fan_native_weighted_lower_assembled503
end
end RectangularH3.FortyEight.SmallWide
