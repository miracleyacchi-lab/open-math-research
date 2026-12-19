import CoreFanNonfullActualLowScalarFee539
import CoreFanNativeWeightedLowerAssembled503
import CoreFanLowSelectionGuards508
import CoreFanPhysicalWidthBranch510

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
open scoped Nat
noncomputable section

set_option maxHeartbeats 600000 in
theorem nonfull_selected_low_fee546 {a b c q : ℕ} {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : Strict a b c) (ha : 13≤a) (hA : a≤24) (hb : 600≤b)
    (hc : 2*L a b≤c+5) (hdef : 3*b<deficit a b c)
    (hq : (q:ℤ)=⌈(deficit a b c:ℝ)/L a b +
      max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉)
    (h : ¬ ComplexSpan a b c (expected a b c))
    (e : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=expected a b c) e≠0)
    (hR : ∀ u : Arm293 a b c (expected a b c) → ℂ,
      ((literalJacPoly294 a b c (expected a b c)).map (eval u)).rank≤Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c (expected a b c) → ℂ, Function.Injective
      (((literalJacPoly294 a b c (expected a b c)).map (eval u)).submatrix _root_.id (e ∘ Sum.inl)).mulVec) :
    ∃ w g : ℕ, Generic (fun x : Arm293 a b c (expected a b c) ⊕ J → ℂ =>
      let r := expected a b c
      let f := fanRawWord307 (r:=r) e
      let m := literalMarkOf294 (x ∘ Sum.inl)
      let T := slices293 (fun p => eval x (f p))
      let Z := actualCoefficient460 Sum.inl f x
      let P := originalMarkedPrefix488 r
      let ν := a*b*c-(literalJac293 m).rank
      finrank ℂ (Z (P 0))=w+g ∧ finrank ℂ (Z (P 1))=g ∧
      (L a b-w≤b-(q+2) → T.rank<c → 0<ν → 0<w → w<L a b →
        0<g ∧ coreFanFee276 a b c w g ((q+2)*(L a b-w)*g))) := by
  classical
  let r := expected a b c
  let A := Arm293 a b c r
  let μ : A ↪ A ⊕ J := Function.Embedding.inl
  obtain ⟨hLC,hLE,hk5,_,hkb,_,hK⟩ := coreFan_low_selection_guards508 s ha hA hb hc hdef hq
  have hr : 0<r := (Nat.zero_le _).trans_lt (critical_contact_budget489 s hLC).2
  let i₀ : Fin r := ⟨0,hr⟩
  have hpre0 : originalMarkedPrefix488 r 0=∅ := by simp [originalMarkedPrefix488]
  have hpre1 : originalMarkedPrefix488 r 1={i₀} := by rw [original_marked_prefix_succ488 hr,hpre0]; rfl
  obtain ⟨w,g,hW⟩ := actual_physical_width_branch510 e hD hr
  refine ⟨w,g,?_⟩
  by_cases hLow : L a b-w≤b-(q+2)
  · obtain ⟨w',g',hFee⟩ := nonfull_actual_low_scalar_fee539 s ha hA hb hc hdef hq h e hD hR hSeed
    have hWeighted := fan_native_weighted_lower_assembled503 s hLC hLE.le e hD hR
      (by omega) (by omega) hkb _ hW (fun x hx i => by
        dsimp only
        have hw := hx.2.2 i
        rw [hw]
        exact hLow)
    have hE := (expected_charge502 (c:=c) s.first s.ordered₁).1
    have hInd := generic_radial_independent511 μ (by omega : r≤a*b)
    apply (((hW.and hWeighted).and hFee).and hInd).mono
    intro x ⟨⟨⟨hWidth,hWt⟩,hF⟩,hRad⟩
    dsimp only
    refine ⟨hWidth.1,hWidth.2.1,fun _ hp hν hw hwl => ?_⟩
    let Z := actualCoefficient460 Sum.inl (fanRawWord307 (r:=r) e) x
    have hz0 : finrank ℂ (Z ∅)=w+g := by
      have hh := hWidth.1
      change finrank ℂ (Z (originalMarkedPrefix488 r 0))=w+g at hh
      rwa [hpre0] at hh
    have hz1 : finrank ℂ (Z {i₀})=g := by
      have hh := hWidth.2.1
      change finrank ℂ (Z (originalMarkedPrefix488 r 1))=g at hh
      rwa [hpre1] at hh
    have hg' : g'=g := (hF.2.1 i₀).symm.trans hz1
    have hw' : w'=w := by
      have ht := hF.1
      change finrank ℂ (Z ∅)=w'+g' at ht
      omega
    have hRes := hF.2.2 hp hν (hw'.symm ▸ hw) (hw'.symm ▸ hwl) (fun d hd => by
      rw [hg']
      exact hWt hRad w g d hWidth.1 hWidth.2.1 (fun i => (hd i).ge))
    rwa [hw',hg'] at hRes
  · exact hW.mono (fun _ hx => ⟨hx.1,hx.2.1,fun hl => (hLow hl).elim⟩)

#print axioms nonfull_selected_low_fee546
end
end RectangularH3.FortyEight.SmallWide
