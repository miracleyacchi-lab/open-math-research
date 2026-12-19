import CoreFanFullActualContactChargeLowGood512
import CoreFanPhysicalWidthBranch510
import CoreFanLowSelectionGuards508
import CoreFanGridTerminal206

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
open scoped BigOperators Nat
noncomputable section
variable {a b c : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
local notation "rr" => expected a b c
local notation "A" => Arm293 a b c rr



set_option maxHeartbeats 1500000 in
/-- CORE_FANS selection supplies the prefix margin. The width predicate
is now the actual first coefficient loss, not an independent open premise. -/
theorem full_actual_contact_charge_selected_low_good516
    (s : Strict a b c) (ha : 13≤a) (hA : a≤24) (hb : 600≤b)
    (hc : 2*L a b≤c+5) (hdef : 3*b<deficit a b c) {q : ℕ}
    (hq : (q:ℤ)=⌈(deficit a b c:ℝ)/L a b +
      max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉)
    (e : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=rr) e≠0)
    (hRank : ∀ u : A → ℂ, ((literalJacPoly294 a b c rr).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : A → ℂ,
      Function.Injective (((literalJacPoly294 a b c rr).map (eval u)).submatrix
        _root_.id (e ∘ Sum.inl)).mulVec) :
    ∃ w g : ℕ, Generic (fun x : A ⊕ J → ℂ =>
      let f := fanRawWord307 (r:=rr) e
      let u := x ∘ Sum.inl
      let m := literalMarkOf294 u
      let T := slices293 (fun p => eval x (f p))
      let R := rawRadialSpan313 u
      let S := extendedContact308 Sum.inl f x
      let B := actualContactPlane449 m T S R
      let Z := actualCoefficient460 Sum.inl f x
      let P := originalMarkedPrefix488 rr
      let ν := a*b*c-(literalJac293 m).rank
      let σ := rr*L a b-c*deficit a b c
      finrank ℂ (Z (P 0))=w+g ∧ finrank ℂ (Z (P 1))=g ∧
      (∀ i, finrank ℂ (range ((S.map R.mkQ).mkQ.comp
        ((rawPairTangent313 u i).map R.mkQ).subtype))=w) ∧
      (L a b-w≤b-(q+2) →
        ∃ d : ℕ, (∀ j, finrank ℂ (B j)=d) ∧
        (T.rank=c →
        (∀ i, 2≤finrank ℂ (ker (fixedPairMatrix364 m i*T).mulVecLin)) →
        w≤c → g*d+ν+σ+(c-w)*finrank ℂ (S.map R.mkQ)≤rr*d))) := by
  obtain ⟨hLC,hLE,hk5,_,hkb,_,hn⟩ :=
    coreFan_low_selection_guards508 s ha hA hb hc hdef hq
  have hr : 0<rr := (Nat.zero_le _).trans_lt (critical_contact_budget489 s hLC).2
  obtain ⟨w,g,hW⟩ := actual_physical_width_branch510 e hD hr
  refine ⟨w,g,?_⟩
  by_cases hlow : L a b-w≤b-(q+2)
  · have hk : deficit a b c ⌈/⌉ (b-1)≤q+2+1 := by omega
    have h := full_actual_contact_charge_low_good512 s hLC hLE.le e hD hRank hSeed
      hk (by omega) hkb _ hW (fun x hx i => by dsimp only; rw [hx.2.2 i]; exact hlow)
    apply (hW.and h).mono
    intro x hx
    dsimp only
    refine ⟨hx.1.1,hx.1.2.1,hx.1.2.2,fun _ => ?_⟩
    obtain ⟨d,hB,hImpl⟩ := hx.2
    refine ⟨d,hB,?_⟩
    intro hT hFix hw
    exact hImpl hT hFix w g hw hx.1.1 hx.1.2.1
  · apply hW.mono
    intro x hx
    exact ⟨hx.1,hx.2.1,hx.2.2,fun hh => (hlow hh).elim⟩

#print axioms full_actual_contact_charge_selected_low_good516
end
end RectangularH3.FortyEight.SmallWide
