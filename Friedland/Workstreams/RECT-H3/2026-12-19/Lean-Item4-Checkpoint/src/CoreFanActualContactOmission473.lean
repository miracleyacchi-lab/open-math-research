import CoreFanContactSubsetSymmetry465
import CoreFanContactOmission453
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

def actualLocalQuotContact473 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (i : Fin r) : Submodule ℂ
      ((Fin a × Fin b → ℂ) ⧸ rawRadialSpan313 (x ∘ inc)) :=
  ((ker ((extendedBorder308 inc word i).map (eval x)).mulVecLin).map
    ((contactImagePoly300 i).map (eval (x ∘ inc))).mulVecLin).map
    (rawRadialSpan313 (x ∘ inc)).mkQ

theorem actual_filtered_quot_contact473 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (U : Finset (Fin r)) :
    (actualFilteredContact463 inc word x U).map (rawRadialSpan313 (x ∘ inc)).mkQ =
    ⨆ i : U, actualLocalQuotContact473 inc word x i.val := by
  rw [actualFilteredContact463,Submodule.map_sup,Submodule.map_iSup]
  have h : (rawRadialSpan313 (x ∘ inc)).map (rawRadialSpan313 (x ∘ inc)).mkQ = ⊥ :=
    le_antisymm (Submodule.map_le_iff_le_comap.mpr (by rw [← LinearMap.ker,Submodule.ker_mkQ])) bot_le
  rw [h,sup_bot_eq]
  rfl

theorem actual_contact_omission473 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (e : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) e≠0) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let D := actualLocalQuotContact473 Sum.inl (fanRawWord307 e) x
      finrank ℂ ↥(⨆ i, D i) < r → ∀ i, omittedContact453 D i=⨆ j, D j) := by
  classical
  apply (actual_filtered_quotient_symmetry465 e hD).mono
  intro x hx
  let D := actualLocalQuotContact473 Sum.inl (fanRawWord307 e) x
  change finrank ℂ ↥(⨆ i, D i) < r → ∀ i, omittedContact453 D i=⨆ j, D j
  intro h
  apply contact_omit_no_loss453 D _ (by simpa using h)
  intro i j
  let U (i : Fin r) := Finset.univ.erase i
  have hr (i : Fin r) : (U i).card=r-1 := by simp [U]
  have hO (i : Fin r) : omittedContact453 D i=⨆ j : U i, D j.val := by
    apply le_antisymm
    · apply iSup_le
      intro j
      exact le_iSup (fun k : U i => D k.val) ⟨j.val, by simpa [U] using j.property⟩
    · apply iSup_le
      intro j
      exact le_iSup (fun k : {k : Fin r // k≠i} => D k.val)
        ⟨j.val, (Finset.mem_erase.mp j.property).1⟩
  have hS := hx (U i) (U j) ((hr i).trans (hr j).symm)
  rw [actual_filtered_quot_contact473,actual_filtered_quot_contact473] at hS
  rw [hO i,hO j]
  exact hS

#print axioms actual_contact_omission473
end
end RectangularH3.FortyEight.SmallWide
