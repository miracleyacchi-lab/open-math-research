import CoreFanFullActualContactChargeLow507
import CoreFanGenericRadialIndependent511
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

theorem full_actual_contact_charge_low_good512 (s : Strict a b c) (hc : L a b<c)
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
      (T.rank=c →
      (∀ i, 2≤finrank ℂ (ker (fixedPairMatrix364 m i*T).mulVecLin)) →
      ∀ w g : ℕ, w≤c →
      finrank ℂ (Z (P 0))=w+g → finrank ℂ (Z (P 1))=g →
      g*d+ν+σ+(c-w)*finrank ℂ (S.map R.mkQ)≤r*d)) := by
  let inc : A ↪ A ⊕ J := ⟨Sum.inl,Sum.inl_injective⟩
  have ha : 0<a := by have := s.first; omega
  have hb : 0<b := by have := s.first; have := s.ordered₁; omega
  obtain ⟨hN,_⟩ := expected_charge502 (c:=c) s.first s.ordered₁
  have hprod : (a-1)*(b-1)+(a-1)+(b-1)+1=a*b := by
    have h := congrArg₂ (· * ·) (Nat.sub_add_cancel (show 1≤a by omega))
      (Nat.sub_add_cancel (show 1≤b by omega))
    nlinarith only [h]
  have hsize : rr-1≤(a-1)*(b-1) := by
    unfold L at hE
    omega
  apply ((((full_actual_contact_charge_low507 s hc hE e hD hRank hSeed hk hk0 hkb good hg hwidth).and
    (fan_raw_word_den_open307 e hSeed)).and
    (generic_radial_independent511 inc (by omega))).and
    (fan_all_radial_intersections_open314 ha hb hsize inc)).mono
  intro x ⟨⟨⟨hOld,hDx⟩,hInd⟩,hRad⟩
  dsimp only at hOld ⊢
  obtain ⟨d,hd,hOld⟩ := hOld
  obtain ⟨hm,hJ⟩ := good_gram_basic510 e hRank x hDx
  refine ⟨d,hd,fun ht hK => hOld ht hm hJ hK hInd ?_⟩
  intro i
  have hp : literalMarkPack294 (literalMarkOf294 (x ∘ Sum.inl))=x ∘ Sum.inl := by
    funext ⟨j,q⟩
    rcases q with q | (q|q) <;> rfl
  rw [literalPairMatrix362,hp]
  exact hRad i

#print axioms full_actual_contact_charge_low_good512
end
end RectangularH3.FortyEight.SmallWide
