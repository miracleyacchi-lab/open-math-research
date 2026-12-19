import CoreFanFullActualContactChargeSelectedLowGood516
import CoreFanOldRankPhysicalBound517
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
theorem full_actual_contact_charge_selected_low_complete520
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
        (T.rank=c → g*d+ν+σ+(c-w)*finrank ℂ (S.map R.mkQ)≤rr*d))) := by
  obtain ⟨w,g,hW⟩ := full_actual_contact_charge_selected_low_good516
    s ha hA hb hc hdef hq e hD hRank hSeed
  let inc : A ↪ A ⊕ J := ⟨Sum.inl,Sum.inl_injective⟩
  let x₀ : Fin a := ⟨0,by omega⟩
  let y₀ : Fin b := ⟨0,by omega⟩
  have hLC : L a b+2≤c := by unfold L at hc ⊢; omega
  have hr : 0<rr := (Nat.zero_le _).trans_lt
    (critical_contact_budget489 s (by omega : L a b<c)).2
  have hDen := fan_raw_word_den_open307 e hSeed
  refine ⟨w,g,((hW.and hDen).and (fan_nonzero_pair_open313 inc x₀ y₀)).mono ?_⟩
  intro x hx
  dsimp only
  refine ⟨hx.1.1.1,hx.1.1.2.1,hx.1.1.2.2.1,fun hLow => ?_⟩
  obtain ⟨d,hB,hI⟩ := hx.1.1.2.2.2 hLow
  refine ⟨d,hB,fun hT => ?_⟩
  have hJ := fan_raw_word_literal_kernel307 e x (hRank (x ∘ Sum.inl)) hx.1.2
  rw [eval_literalJac294] at hJ
  let f := fanRawWord307 (r:=rr) e
  have hG (i : Fin rr) := actual_old_rank_physical_bound517 Sum.inl f x i
    ⟨x₀,(hx.2 i).1⟩ ⟨y₀,(hx.2 i).2⟩ hJ hLC
  let i₀ : Fin rr := ⟨0,hr⟩
  have hw : w≤L a b := (hx.1.1.2.2.1 i₀).symm.le.trans (hG i₀).1
  exact hI hT (fun i => (hG i).2) (show w≤c by omega)

#print axioms full_actual_contact_charge_selected_low_complete520
end
end RectangularH3.FortyEight.SmallWide
