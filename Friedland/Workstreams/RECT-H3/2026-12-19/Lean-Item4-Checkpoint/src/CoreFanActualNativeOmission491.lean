import CoreFanActualLabelContact490

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact

theorem actual_native_contact_sum491 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) :
    let R := rawRadialSpan313 (x ∘ e)
    let S := extendedContact308 e f x
    (⨆ i, actualLocalQuotContact473 e f x i) = S.map R.mkQ := by
  dsimp only
  let R := rawRadialSpan313 (x ∘ e)
  unfold extendedContact308 actualContactSum302
  change _ = (_ ⊔ R).map R.mkQ
  rw [Submodule.map_sup,Submodule.map_iSup,show R.map R.mkQ=⊥ by simp,sup_bot_eq]
  apply iSup_congr
  intro i
  unfold actualLocalQuotContact473
  rw [extendedBorder_eval308]

set_option maxHeartbeats 1000000 in
theorem actual_native_contact_omission491 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) s ≠ 0) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let e := (Sum.inl : Arm293 a b c r → Arm293 a b c r ⊕ J)
      let f := fanRawWord307 (r:=r) s
      let m := literalMarkOf294 (x ∘ e)
      let T := slices293 (fun p => eval x (f p))
      let R := rawRadialSpan313 (x ∘ e)
      let S := extendedContact308 e f x
      let B := actualContactPlane449 m T S R
      (⨆ i, B i) = ⊤ ∧
      (finrank ℂ (S.map R.mkQ) < r → ∀ i, omittedContact453 B i = ⊤)) := by
  apply (actual_contact_omission473 s hD).mono
  intro x hx
  dsimp only
  let e := (Sum.inl : Arm293 a b c r → Arm293 a b c r ⊕ J)
  let f := fanRawWord307 (r:=r) s
  let m := literalMarkOf294 (x ∘ e)
  let T := slices293 (fun p => eval x (f p))
  let R := rawRadialSpan313 (x ∘ e)
  let S := extendedContact308 e f x
  let V := S.map R.mkQ
  let B := actualContactPlane449 m T S R
  let C := actualLocalQuotContact473 e f x
  change finrank ℂ ↥(⨆ i, C i) < r → ∀ i, omittedContact453 C i = ⨆ j, C j at hx
  have hSum : (⨆ i, C i) = V := actual_native_contact_sum491 e f x
  have hC (i : Fin r) : (B i).map V.subtype = C i := by
    unfold B actualContactPlane449
    rw [← actual_label_contact_eq490 e f x i]
    change ((C i).comap V.subtype).map V.subtype = C i
    rw [Submodule.map_comap_subtype,inf_eq_right.mpr ((le_iSup C i).trans hSum.le)]
  have hTop (D : Submodule ℂ V) (h : D.map V.subtype = V) : D = ⊤ := by
    apply eq_top_iff.mpr
    intro u _
    have hu : u.val ∈ D.map V.subtype := h.symm ▸ u.property
    obtain ⟨v,hv,he⟩ := hu
    exact (Subtype.ext he) ▸ hv
  refine ⟨hTop _ ?_,fun hr i => hTop _ ?_⟩
  · rw [Submodule.map_iSup]
    change (⨆ i, (B i).map V.subtype) = V
    exact (iSup_congr hC).trans hSum
  · unfold omittedContact453
    rw [Submodule.map_iSup]
    change (⨆ j : {j : Fin r // j ≠ i}, (B j.val).map V.subtype) = V
    have hdim : finrank ℂ ↥(⨆ j, C j) < r := by rw [hSum]; exact hr
    have hh : omittedContact453 C i = V := (hx hdim i).trans hSum
    change (⨆ j : {j : Fin r // j ≠ i}, C j.val) = V at hh
    calc
      _ = (⨆ j : {j : Fin r // j ≠ i}, C j.val) :=
        iSup_congr fun j : {j : Fin r // j ≠ i} => hC j.val
      _ = V := hh

#print axioms actual_native_contact_omission491
end RectangularH3.FortyEight.SmallWide
