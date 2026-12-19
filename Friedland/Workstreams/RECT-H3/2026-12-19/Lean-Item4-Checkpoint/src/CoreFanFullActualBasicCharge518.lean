import CoreFanFullMarkedRankChargeAmbient497
import CoreFanMarkedPrefix488
import CoreFanUpperRawReplay499
import CoreFanFullContactFeeCancellation518

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
open scoped Nat BigOperators
noncomputable section

/-- Upper bound on the actual full-support chart, after cancelling any
rank contribution proven in the same native labelled tensor space. -/
theorem full_actual_basic_charge518 {a b c : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : Strict a b c) (e : I ⊕ J ≃ Fiber293 a b c)
    (hD : fanRawPolyDen307 (r:=expected a b c) e≠0)
    (hR : ∀ u : Arm293 a b c (expected a b c) → ℂ,
      ((literalJacPoly294 a b c (expected a b c)).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c (expected a b c) → ℂ,
      Function.Injective (((literalJacPoly294 a b c (expected a b c)).map (eval u)).submatrix
        _root_.id (e ∘ Sum.inl)).mulVec) :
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
      T.rank=c → (∀ p : Mark293 a b c r, (literalJac293 p).rank≤(literalJac293 m).rank) →
      literalJac293 m *ᵥ (fun p => T p.1 p.2)=0 →
      (∀ i, 2≤finrank ℂ (ker (fixedPairMatrix364 m i*T).mulVecLin)) →
      LinearIndependent ℂ (literalRadial302 u) →
      (∀ i, R ⊓ range (literalPairMatrix362 m i).mulVecLin =
        Submodule.span ℂ {literalRadial302 u i}) →
      ∀ w g fee d ν σ : ℕ, w≤c →
      finrank ℂ (Z (P 0))=w+g →
      g*finrank ℂ (S.map R.mkQ)+fee≤
        finrank ℂ (labelledContactTensor403 (fun i => Z {i}) B) →
      (∑ i, finrank ℂ (B i))=r*d →
      deficit a b c+r=a*b → σ+c*deficit a b c=r*L a b →
      ν+(literalJac293 m).rank=a*b*c →
      fee+ν+σ+(c-w)*finrank ℂ (S.map R.mkQ)≤r*d) := by
  obtain ⟨_,_,q,hq,hUpper⟩ := full_marked_rank_charge_ambient497 e hR hSeed
  have hqO : Generic (fun x => eval x q≠0) := ⟨q,hq,fun _ h => h⟩
  have hDO : Generic (fun x => eval x (fanRawPolyDen307 e)≠0) := ⟨_,hD,fun _ h => h⟩
  apply (hqO.and hDO).mono
  intro x hx
  dsimp only
  intro hT hm hJ hK hInd hRad w g fee d ν σ hw hZ0 hLower hB hE hσ hν
  let r := expected a b c
  let u := x ∘ Sum.inl
  let f := fanRawWord307 (r:=r) e
  let m := literalMarkOf294 u
  let T := slices293 (fun p => eval x (f p))
  let S := extendedContact308 Sum.inl f x
  let R := rawRadialSpan313 u
  let B := actualContactPlane449 m T S R
  let Z := actualCoefficient460 Sum.inl f x
  have hPack : literalMarkPack294 m=u := by
    funext ⟨i,k⟩
    rcases k with k | (k|k) <;> rfl
  have hEq : upperRawPoint447 e m T=x := upper_raw_replay499 e x hx.2
  have hDen : eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 e)≠0 := by
    rw [hPack]
    have hLeft : (Sum.elim u (fun _ : J => (0:ℂ))) ∘ Sum.inl = x ∘ Sum.inl := rfl
    simpa only [fan_raw_poly_eval_den307,fan_raw_poly_eval_pivot307,hLeft] using hx.2
  have hG : eval (upperRawPoint447 e m T) q≠0 := by rw [hEq]; exact hx.1
  have hUpper' := (hUpper m T hT hm hJ hK hG hDen (hPack.symm ▸ hInd) (hPack.symm ▸ hRad)).2
  rw [hEq,hPack,hT] at hUpper'
  have hZ : Z (originalMarkedPrefix488 r 0)=Z ∅ := by
    congr 1
    simp [originalMarkedPrefix488]
  change finrank ℂ (Z (originalMarkedPrefix488 r 0))=w+g at hZ0
  rw [hZ] at hZ0
  change (∑ i, finrank ℂ (B i))=r*d at hB
  change _ ≤ (∑ i, finrank ℂ (B i))+2*r+(literalJac293 m).rank+
    finrank ℂ (Z ∅)*finrank ℂ (S.map R.mkQ) at hUpper'
  rw [hB,hZ0] at hUpper'
  have ha := s.first
  have hab := s.ordered₁
  have hL : L a b+2=a+b := by unfold L; omega
  exact full_contact_fee_cancellation518 a b c r (deficit a b c) (L a b) w g
    (finrank ℂ (S.map R.mkQ)) fee d _ (literalJac293 m).rank ν σ hL hE hσ hν hw hLower hUpper'

#print axioms full_actual_basic_charge518
end
end RectangularH3.FortyEight.SmallWide
