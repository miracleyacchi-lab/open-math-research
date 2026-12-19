import CoreFanFullActualContactCharge500
import CoreFanNativeMarkedShort501
import CoreFanNativePlaneSymmetry505
import CoreFanExpectedCharge502

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
open scoped BigOperators Nat
noncomputable section
variable {a b c k : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
local notation "rr" => expected a b c
local notation "A" => Arm293 a b c rr


local notation "n₀" => (deficit a b c ⌈/⌉ (b-1))

theorem full_actual_contact_charge_low507 (s : Strict a b c) (hc : L a b<c)
    (hE : L a b≤deficit a b c) (e : I ⊕ J ≃ Fiber293 a b c)
    (hD : fanRawPolyDen307 (r:=rr) e≠0)
    (hRank : ∀ u : A → ℂ, ((literalJacPoly294 a b c rr).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : A → ℂ,
      Function.Injective (((literalJacPoly294 a b c rr).map (eval u)).submatrix
        _root_.id (e ∘ Sum.inl)).mulVec)
    (hk : n₀≤k+1) (hk0 : 0<k) (hkb : k≤b)
    (good : (A ⊕ J → ℂ) → Prop) (hg : Generic good)
    (hwidth : ∀ u, good u → ∀ i,
      let R := rawRadialSpan313 (u ∘ Sum.inl)
      let C := extendedContact308 Sum.inl (fanRawWord307 e) u
      let T := rawPairTangent313 (u ∘ Sum.inl) i
      L a b - finrank ℂ (range ((C.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) ≤ b-k) :
    Generic (fun x : Arm293 a b c (expected a b c) ⊕ J → ℂ =>
      let r := expected a b c
      let f := fanRawWord307 (r:=r) e
      let u := x ∘ Sum.inl
      let m := literalMarkOf294 u
      let T := slices293 (fun p => eval x (f p))
      let R := rawRadialSpan313 u
      let S := extendedContact308 Sum.inl f x
      let B := actualContactPlane449 m T S R
      let Z := actualCoefficient460 Sum.inl f x
      let P := originalMarkedPrefix488 r
      let ν := a*b*c-(literalJac293 m).rank
      let σ := r*L a b-c*deficit a b c
      ∃ d : ℕ, (∀ j, finrank ℂ (B j)=d) ∧
      (T.rank=c → (∀ p : Mark293 a b c r, (literalJac293 p).rank≤(literalJac293 m).rank) →
      literalJac293 m *ᵥ (fun p => T p.1 p.2)=0 →
      (∀ i, 2≤finrank ℂ (ker (fixedPairMatrix364 m i*T).mulVecLin)) →
      LinearIndependent ℂ (literalRadial302 u) →
      (∀ i, R ⊓ range (literalPairMatrix362 m i).mulVecLin =
        Submodule.span ℂ {literalRadial302 u i}) →
      ∀ w g : ℕ, w≤c →
      finrank ℂ (Z (P 0))=w+g → finrank ℂ (Z (P 1))=g →
      g*d+ν+σ+(c-w)*finrank ℂ (S.map R.mkQ)≤r*d)) := by
  apply (((full_actual_contact_charge500 s hc e hD hRank hSeed).and
    (fan_native_marked_short501 s hc hE e hD hRank hk hk0 hkb good hg hwidth)).and
    (actual_native_plane_symmetry505 e hD)).mono
  intro z hz
  dsimp only
  obtain ⟨d,hEq,hSum⟩ := hz.2
  refine ⟨d,hEq,?_⟩
  intro hT hm hJ hK hInd hRad w g hw h0 h1
  obtain ⟨hE',hσ⟩ := expected_charge502 (c:=c) s.first s.ordered₁
  let m := literalMarkOf294 (z ∘ Sum.inl)
  have hν : a*b*c-(literalJac293 m).rank+(literalJac293 m).rank=a*b*c :=
    Nat.sub_add_cancel (by simpa [Fiber293] using Matrix.rank_le_card_width (literalJac293 m))
  exact hz.1.1 hT hm hJ hK hInd hRad w g d d _ _ hw h0 h1
    (hz.1.2 d fun j => (hEq j).ge) hSum hE' hσ hν

#print axioms full_actual_contact_charge_low507
end
end RectangularH3.FortyEight.SmallWide
