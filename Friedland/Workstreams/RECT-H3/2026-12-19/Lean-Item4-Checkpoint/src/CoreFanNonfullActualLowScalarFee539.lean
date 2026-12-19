import CoreFanGenericBasicLower530
import CoreFanNonfullGramBound538
import CoreFanNonfullRankCancellation512
import CoreFanScalarFeeFromCharges517
import CoreFanActualContactWidthSlack527
import CoreFanActualScalarDimensions513
import CoreFanCriticalContactBudget489

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 700000 in
theorem nonfull_actual_low_scalar_fee539 {a b c : ℕ} {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : Strict a b c) (ha : 13≤a) (hA : a≤24) (hb : 600≤b)
    (hc : 2*L a b≤c+5) (hdef : 3*b<deficit a b c) {q : ℕ}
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
      let u := x ∘ Sum.inl
      let m := literalMarkOf294 u
      let T := slices293 (fun p => eval x (f p))
      let Z := actualCoefficient460 Sum.inl f x
      let S := extendedContact308 Sum.inl f x
      let R := rawRadialSpan313 u
      let B := actualContactPlane449 m T S R
      let ν := a*b*c-(literalJac293 m).rank
      finrank ℂ (Z ∅)=w+g ∧ (∀ i, finrank ℂ (Z {i})=g) ∧
      (T.rank<c → 0<ν → 0<w → w<L a b →
        (∀ d : ℕ, (∀ i, finrank ℂ (B i)=d) →
          g*finrank ℂ (S.map R.mkQ)+g*d ≤
            finrank ℂ (labelledContactTensor403 (fun i => Z {i}) B)) →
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
  obtain ⟨hN,hσ⟩ := expected_charge502 (c:=c) s.first s.ordered₁
  change deficit a b c + r = a*b at hN
  have hSize : r-1≤(a-1)*(b-1) := by
    have hP : (a-1)*(b-1)+(a-1)+(b-1)+1=a*b := by
      have h := congrArg₂ (· * ·) (Nat.sub_add_cancel (show 1≤a by omega))
        (Nat.sub_add_cancel (show 1≤b by omega))
      nlinarith only [h]
    unfold L at hE
    omega
  obtain ⟨w,g,hBasic⟩ := folded_generic_basic_lower530 s hLC e hD hR hSeed
  have hRad := (generic_radial_independent511 μ (by omega : r≤a*b)).and
    (fan_all_radial_intersections_open314 ha0 hb0 hSize μ)
  refine ⟨w,g,?_⟩
  apply ((((hBasic.and (nonfull_gram_bound538 e h hR hSeed ha0 hb0 hSize (by omega))).and
    (fan_defect_slice_max_open315 h e hR hSeed)).and hRad).and
    (fan_nonzero_pair_open313 μ p₀ q₀)).mono
  intro x ⟨⟨⟨⟨hBa,hUpper⟩,hJac,hMax,hSupp⟩,⟨hInd,hRad⟩⟩,hMark⟩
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
  have hZ : finrank ℂ (Z ∅)=w+g := hBa.1.trans (Nat.add_comm _ _)
  refine ⟨hZ,hBa.2.1,fun hT hν hw hwl hEx => ?_⟩
  obtain ⟨d,hB,hBasic⟩ := hBa.2.2
  have hExact := hEx d hB
  rw [eval_literalJac294] at hJac
  have hNS := fan_actual_nonfull_contact340 Sum.inl f x hJac hMax hSupp hT
  have hP := nonfull_coefficient_align536 Sum.inl f x hNS
  change Z ∅ = range T.mulVecLin at hP
  have hpRank : T.rank=w+g := by
    have he := hZ
    rwa [hP] at he
  have hSum : (∑ i, finrank ℂ (B i))=r*d := by
    calc
      _ = ∑ _ : Fin r, d := Finset.sum_congr rfl (fun i _ => hB i)
      _ = _ := by simp
  have hνJ : ν+(literalJac293 m).rank=a*b*c := Nat.sub_add_cancel (by
    simpa [Fiber293] using Matrix.rank_le_card_width (literalJac293 m))
  have hDim := actual_scalar_flag_dims513 Sum.inl f x hInd
  change finrank ℂ (Z ∅)+H=deficit a b c at hDim
  rw [hZ] at hDim
  have hEH : finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R) - T.rank = H := by
    have hD := fan_actual_nonfull_width340 Sum.inl f x hNS
    change T.rank + H = finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R) at hD
    rw [add_comm] at hD
    exact (Nat.eq_sub_of_add_eq hD).symm
  have hCharge : σ+c*deficit a b c=r*L a b := by
    exact hσ
  have hRD : r*(a+b+c)=2*r+σ+a*b*c := by
    have hL : L a b+2=a+b := by unfold L; omega
    calc
      _ = r*(L a b+2+c) := by rw [hL]
      _ = r*L a b+2*r+c*r := by rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm r 2,Nat.mul_comm r c]
      _ = 2*r+σ+c*(deficit a b c+r) := by rw [← hCharge,Nat.mul_add]; ac_rfl
      _ = _ := by rw [hN,Nat.mul_comm c (a*b)]
  let D := finrank ℂ (labelledContactTensor403 (fun i => Z {i}) B)
  have hUp := hUpper hT
  change D + (c-T.rank)*(finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R)-T.rank) +
    r*(a+b+c) ≤ (∑ i, finrank ℂ (B i)) + 2*r + (literalJac293 m).rank at hUp
  rw [hEH,hpRank,hRD,hSum,← hνJ] at hUp
  have hpg : w+g ≤ c := by rw [← hpRank]; exact hT.le
  have hMul : (c-(w+g))*H+g*H=(c-w)*H := by
    rw [← Nat.add_mul]
    congr 1
    omega
  change g*H+w*d ≤ D at hBasic
  change g*H+g*d ≤ D at hExact
  have hBasic' : w*d+ν+σ+(c-w)*H≤r*d := by omega
  have hExact' : g*d+ν+σ+(c-w)*H≤r*d := by omega
  let ww := finrank ℂ (range ((S.map R.mkQ).mkQ.comp
    ((rawPairTangent313 (x ∘ Sum.inl) i₀).map R.mkQ).subtype))
  have hMul : (c-(w+g))*H+g*H=(c-w)*H := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hBasic' : w*d+ν+σ+(c-w)*H≤r*d := by omega
  have hExact' : g*d+ν+σ+(c-w)*H≤r*d := by omega
  let ww := finrank ℂ (range ((S.map R.mkQ).mkQ.comp
    ((rawPairTangent313 (x ∘ Sum.inl) i₀).map R.mkQ).subtype))
  have hM := actual_contact_width_slack527 Sum.inl f x i₀ p₀ q₀ (hMark i₀).1 (hMark i₀).2 (hRad i₀)
  change finrank ℂ (B i₀)+ww≤L a b at hM
  rw [hB i₀] at hM
  have hWidth := actual_coefficient_physical_width509 Sum.inl f x i₀
  change finrank ℂ (Z {i₀}) + ww = finrank ℂ (Z ∅) at hWidth
  have hg₀ := hBa.2.1 i₀
  change finrank ℂ (Z {i₀}) = g at hg₀
  rw [hg₀,hZ] at hWidth
  have hMW : d+w≤L a b := by omega
  have hK : ((q+2:ℕ):ℝ)=((⌈(deficit a b c:ℝ)/L a b +
      max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉ : ℤ):ℝ)+2 := by
    rw [← hq,Nat.cast_add,Int.cast_natCast,Nat.cast_ofNat]
  exact core_fan_low_fee_from_charges517 s ha (by omega) hE hw hwl hν
    (Nat.add_sub_of_le hMW) hDim.symm (by rw [add_comm]; exact hσ.symm) hBasic' hExact' hK

#print axioms nonfull_actual_low_scalar_fee539
end
end RectangularH3.FortyEight.SmallWide
