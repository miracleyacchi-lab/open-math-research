import CoreFanGenericBasicLower530
import CoreFanFullActualContactChargeSelectedLowComplete520
import CoreFanFullActualBasicCharge518
import CoreFanScalarFeeFromCharges517
import CoreFanActualContactWidthSlack527

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 700000 in
theorem full_actual_low_scalar_fee531 {a b c : ℕ} {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : Strict a b c) (ha : 13≤a) (hA : a≤24) (hb : 600≤b)
    (hc : 2*L a b≤c+5) (hdef : 3*b<deficit a b c) {q : ℕ}
    (hq : (q:ℤ)=⌈(deficit a b c:ℝ)/L a b +
      max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉)
    (e : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=expected a b c) e≠0)
    (hR : ∀ u : Arm293 a b c (expected a b c) → ℂ,
      ((literalJacPoly294 a b c (expected a b c)).map (eval u)).rank≤Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c (expected a b c) → ℂ, Function.Injective
      (((literalJacPoly294 a b c (expected a b c)).map (eval u)).submatrix _root_.id (e ∘ Sum.inl)).mulVec) :
    ∃ w g : ℕ, Generic (fun x : Arm293 a b c (expected a b c) ⊕ J → ℂ =>
      let r := expected a b c
      let f := fanRawWord307 (r:=r) e
      let u := x ∘ Sum.inl
      let m := literalMarkOf294 u
      let T := slices293 (fun p => eval x (f p))
      let Z := actualCoefficient460 Sum.inl f x
      let ν := a*b*c-(literalJac293 m).rank
      finrank ℂ (Z ∅)=w+g ∧
      (L a b-w≤b-(q+2) → T.rank=c → 0<ν → 0<w → w<L a b →
        0<g ∧ coreFanFee276 a b c w g ((q+2)*(L a b-w)*g))) := by
  classical
  let r := expected a b c
  let A := Arm293 a b c r
  let f := fanRawWord307 (r:=r) e
  let μ : A ↪ A ⊕ J := Function.Embedding.inl
  have hLC : L a b+2≤c := by unfold L at hc ⊢; omega
  have hE : L a b<deficit a b c := by
    have hab := s.ordered₁
    unfold L
    omega
  have hb0 : 0<b := by omega
  have ha0 : 0<a := by omega
  have hr : 0<r := (Nat.zero_le _).trans_lt (critical_contact_budget489 s (by omega : L a b<c)).2
  let i₀ : Fin r := ⟨0,hr⟩
  let p₀ : Fin a := ⟨0,ha0⟩
  let q₀ : Fin b := ⟨0,hb0⟩
  have hpre0 : originalMarkedPrefix488 r 0=∅ := by simp [originalMarkedPrefix488]
  have hpre1 : originalMarkedPrefix488 r 1={i₀} := by rw [original_marked_prefix_succ488 hr,hpre0]; rfl
  obtain ⟨hN,hσ⟩ := expected_charge502 (c:=c) s.first s.ordered₁
  change deficit a b c + r = a*b at hN
  have hSize : r-1≤(a-1)*(b-1) := by
    have hP : (a-1)*(b-1)+(a-1)+(b-1)+1=a*b := by
      have h := congrArg₂ (· * ·) (Nat.sub_add_cancel (show 1≤a by omega))
        (Nat.sub_add_cancel (show 1≤b by omega))
      nlinarith only [h]
    unfold L at hE
    omega
  obtain ⟨w,g,hExact⟩ := full_actual_contact_charge_selected_low_complete520 s ha hA hb hc hdef hq e hD hR hSeed
  obtain ⟨w',g',hBasic⟩ := folded_generic_basic_lower530 s hLC e hD hR hSeed
  have hRad := (generic_radial_independent511 μ (by omega : r≤a*b)).and
    (fan_all_radial_intersections_open314 ha0 hb0 hSize μ)
  refine ⟨w,g,?_⟩
  apply (((((hExact.and hBasic).and (full_actual_basic_charge518 s e hD hR hSeed)).and hRad).and
    (fan_raw_word_den_open307 e hSeed)).and (fan_nonzero_pair_open313 μ p₀ q₀)).mono
  intro x hx
  obtain ⟨⟨⟨⟨⟨hEx,hBa⟩,hUpper⟩,⟨hInd,hRad⟩⟩,hDen⟩,hMark⟩ := hx
  dsimp only
  let m := literalMarkOf294 (x ∘ Sum.inl)
  let T := slices293 (fun p => eval x (f p))
  let R := rawRadialSpan313 (x ∘ Sum.inl)
  let S := extendedContact308 Sum.inl f x
  let B := actualContactPlane449 m T S R
  let Z := actualCoefficient460 Sum.inl f x
  let H := finrank ℂ (S.map R.mkQ)
  let ν := a*b*c-(literalJac293 m).rank
  let σ := r*L a b-c*deficit a b c
  have hZ : finrank ℂ (Z ∅)=w+g := by
    have h := hEx.1
    change finrank ℂ (Z (originalMarkedPrefix488 r 0))=w+g at h
    rwa [hpre0] at h
  refine ⟨hZ,fun hLow hT hν hw hwl => ?_⟩
  have hg : g'=g := (hBa.2.1 i₀).symm.trans (by
    have h := hEx.2.1
    change finrank ℂ (Z (originalMarkedPrefix488 r 1))=g at h
    rwa [hpre1] at h)
  have hw' : w'=w := by
    have h := hBa.1
    change finrank ℂ (Z ∅)=g'+w' at h
    omega
  obtain ⟨d,hB,hExact⟩ := hEx.2.2.2 hLow
  obtain ⟨d',hB',hBasic⟩ := hBa.2.2
  have hd : d'=d := (hB' i₀).symm.trans (hB i₀)
  rw [hg,hw',hd] at hBasic
  obtain ⟨hm,hJac⟩ := good_gram_basic510 e hR x hDen
  have hNull (i : Fin r) := (actual_old_rank_physical_bound517 Sum.inl f x i
    ⟨p₀,(hMark i).1⟩ ⟨q₀,(hMark i).2⟩ hJac hLC).2
  have hp : literalMarkPack294 m=x ∘ Sum.inl := by
    funext ⟨i,z⟩
    rcases z with z|(z|z) <;> rfl
  have hRad' (i : Fin r) : R ⊓ range (literalPairMatrix362 m i).mulVecLin =
      ℂ ∙ literalRadial302 (x ∘ Sum.inl) i := by
    rw [literalPairMatrix362,hp]
    exact hRad i
  have hSum : (∑ i, finrank ℂ (B i))=r*d := by
    calc
      _ = ∑ _ : Fin r, d := Finset.sum_congr rfl (fun i _ => hB i)
      _ = _ := by simp
  have hνJ : ν+(literalJac293 m).rank=a*b*c := Nat.sub_add_cancel (by
    simpa [Fiber293] using Matrix.rank_le_card_width (literalJac293 m))
  have hBasic' := hUpper hT hm hJac hNull hInd hRad' w g (w*d) d ν σ
    (hwl.le.trans (by omega)) hEx.1 hBasic hSum hN hσ hνJ
  have hExact' := hExact hT
  have hDim := actual_scalar_flag_dims513 Sum.inl f x hInd
  change finrank ℂ (Z ∅)+H=deficit a b c at hDim
  rw [hZ] at hDim
  have hM := actual_contact_width_slack527 Sum.inl f x i₀ p₀ q₀ (hMark i₀).1 (hMark i₀).2 (hRad i₀)
  change finrank ℂ (B i₀)+_≤L a b at hM
  rw [hB i₀,hEx.2.2.1 i₀] at hM
  have hK : ((q+2:ℕ):ℝ)=((⌈(deficit a b c:ℝ)/L a b +
      max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉ : ℤ):ℝ)+2 := by
    rw [← hq,Nat.cast_add,Int.cast_natCast,Nat.cast_ofNat]
  exact core_fan_low_fee_from_charges517 s ha (by omega) hE hw hwl hν
    (Nat.add_sub_of_le hM) hDim.symm (by rw [add_comm]; exact hσ.symm) hBasic' hExact' hK

#print axioms full_actual_low_scalar_fee531
end
end RectangularH3.FortyEight.SmallWide
