import CoreFanActualMarkedFiltration491
import CoreFanActualNativeOmission491
import CoreFanCriticalContactBudget489

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
open scoped Nat
noncomputable section

theorem actual_radial_quot_contact_cap498 {a b c r : ℕ}
    (x : Arm293 a b c r → ℂ) (S : Submodule ℂ (Fin a × Fin b → ℂ))
    (hind : LinearIndependent ℂ (literalRadial302 x)) :
    finrank ℂ (S.map (rawRadialSpan313 x).mkQ)≤a*b-r := by
  let R := rawRadialSpan313 x
  have hRad : finrank ℂ R=r := by
    unfold R rawRadialSpan313
    rw [finrank_span_eq_card hind,Fintype.card_fin]
  have hDim := R.finrank_quotient_add_finrank
  rw [hRad,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin] at hDim
  have hM := Submodule.finrank_le (S.map R.mkQ)
  change finrank ℂ (S.map R.mkQ)≤a*b-r
  omega

/-- The native actual flag lower bound; only the short-prefix rank
bound and the initial two coefficient widths remain as local inputs. -/
theorem actual_native_weighted_lower498 {a b c : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : Strict a b c) (hc : L a b<c) (e : I ⊕ J ≃ Fiber293 a b c)
    (hD : fanRawPolyDen307 (r:=expected a b c) e≠0) :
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
      let n := deficit a b c ⌈/⌉ (b-1)
      LinearIndependent ℂ (literalRadial302 u) →
      ∀ w g t : ℕ, finrank ℂ (Z (P 0))=w+g → finrank ℂ (Z (P 1))=g →
      (∀ i<n, Z (P i)≠⊥ → i*t≤finrank ℂ ↥(⨆ j : P i, B j.val)) →
      g*finrank ℂ (S.map R.mkQ)+g*t≤finrank ℂ (labelledContactTensor403 (fun j => Z {j}) B)) := by
  apply (((actual_marked_filtration491 e hD).and (actual_native_contact_omission491 e hD)).and
    (actual_terminal_expected479 s e hD)).mono
  intro x hx
  dsimp only
  intro hInd w g t hw hg hShort
  let r := expected a b c
  let u := x ∘ Sum.inl
  let f := fanRawWord307 (r:=r) e
  let S := extendedContact308 Sum.inl f x
  let R := rawRadialSpan313 u
  let B := actualContactPlane449 (literalMarkOf294 u) (slices293 (fun p => eval x (f p))) S R
  let n := deficit a b c ⌈/⌉ (b-1)
  have hBudget := critical_contact_budget489 s hc
  have hn : n<r := hBudget.2
  have hdim : finrank ℂ (S.map R.mkQ)<r :=
    (actual_radial_quot_contact_cap498 u S hInd).trans_lt hBudget.1
  have hEnd := hx.2 (originalMarkedPrefix488 r n) (original_marked_prefix_card488 hn.le)
  exact hx.1.1 ↥(S.map R.mkQ) B n w g t hn hEnd hw hg (hx.1.2.2 hdim) hShort

#print axioms actual_radial_quot_contact_cap498
#print axioms actual_native_weighted_lower498
end
end RectangularH3.FortyEight.SmallWide
