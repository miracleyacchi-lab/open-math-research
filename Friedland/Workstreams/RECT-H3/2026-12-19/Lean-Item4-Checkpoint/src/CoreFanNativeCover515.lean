import CoreFanContactSymmetricCover514
import CoreFanActualNativeOmission491

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

theorem actual_native_filtered_rank515 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (U : Finset (Fin r)) :
    let R := rawRadialSpan313 (x ∘ e)
    let S := extendedContact308 e f x
    let B := actualContactPlane449 (literalMarkOf294 (x ∘ e))
      (slices293 (fun p => eval x (f p))) S R
    finrank ℂ (selectedContact514 B U) =
      finrank ℂ ((actualFilteredContact463 e f x U).map R.mkQ) := by
  dsimp only
  let R := rawRadialSpan313 (x ∘ e)
  let S := extendedContact308 e f x
  let V := S.map R.mkQ
  let B := actualContactPlane449 (literalMarkOf294 (x ∘ e)) (slices293 (fun p => eval x (f p))) S R
  let C := actualLocalQuotContact473 e f x
  have hSum : (⨆ i, C i)=V := actual_native_contact_sum491 e f x
  have hC (i : Fin r) : (B i).map V.subtype=C i := by
    unfold B actualContactPlane449
    rw [← actual_label_contact_eq490 e f x i]
    change ((C i).comap V.subtype).map V.subtype=C i
    rw [Submodule.map_comap_subtype,inf_eq_right.mpr ((le_iSup C i).trans hSum.le)]
  have h : (selectedContact514 B U).map V.subtype = ⨆ i : U, C i.val := by
    unfold selectedContact514
    rw [Submodule.map_iSup]
    exact iSup_congr (fun i => hC i.val)
  rw [actual_filtered_quot_contact473,← h]
  exact (Submodule.equivMapOfInjective V.subtype V.subtype_injective _).finrank_eq

theorem actual_native_cover515 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (e : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) e≠0) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let f := fanRawWord307 (r:=r) e
      let u := x ∘ Sum.inl
      let R := rawRadialSpan313 u
      let S := extendedContact308 Sum.inl f x
      let B := actualContactPlane449 (literalMarkOf294 u) (slices293 (fun p => eval x (f p))) S R
      ∀ U : Finset (Fin r), finrank ℂ (S.map R.mkQ)≤U.card → selectedContact514 B U=⊤) := by
  apply ((actual_filtered_quotient_symmetry465 e hD).and
    (actual_native_contact_omission491 e hD)).mono
  intro x hx
  dsimp only
  intro U hU
  let f := fanRawWord307 (r:=r) e
  let R := rawRadialSpan313 (x ∘ Sum.inl)
  let S := extendedContact308 Sum.inl f x
  let B := actualContactPlane449 (literalMarkOf294 (x ∘ Sum.inl))
    (slices293 (fun p => eval x (f p))) S R
  have hTop : (⨆ i, B i)=⊤ := hx.2.1
  have hSym (A C : Finset (Fin r)) (h : A.card=C.card) :
      finrank ℂ (selectedContact514 B A)=finrank ℂ (selectedContact514 B C) := by
    rw [actual_native_filtered_rank515 Sum.inl f x A,actual_native_filtered_rank515 Sum.inl f x C]
    exact hx.1 A C h
  have hCover := contact_symmetric_cover514 B hSym U (by rw [hTop,finrank_top]; exact hU)
  exact hCover.trans hTop

#print axioms actual_native_filtered_rank515
#print axioms actual_native_cover515
end
end RectangularH3.FortyEight.SmallWide
