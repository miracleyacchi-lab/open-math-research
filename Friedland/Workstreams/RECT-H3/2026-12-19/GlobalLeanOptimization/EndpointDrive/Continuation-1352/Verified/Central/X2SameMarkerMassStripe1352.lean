import X2EasyActualSlots0945

namespace RectangularH3.X2
open Module Submodule
open scoped Classical

variable {k F R : Type*} [Field k] [Fintype R] [DecidableEq F]

noncomputable def massStripeY1352 (a : R ↪ F) (l : F) : Option R → k := by
  classical
  exact Pi.single none 1 + ∑ r : R, if a r=l then Pi.single (some r) 1 else 0

noncomputable def massStripeW1352 (a : R ↪ F) (b : R → F) (r : R) : F → k :=
  Pi.single (a r) 1 - Pi.single (b r) 1

theorem mass_stripe_primary1352 (a : R ↪ F) (r : R) :
    massStripeY1352 (k:=k) a (a r) = Pi.single none 1 + Pi.single (some r) 1 := by
  classical
  unfold massStripeY1352
  congr 1
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ hj
    exact if_neg (fun e => hj (a.injective e))
  · simp

theorem mass_stripe_nonprimary1352 (a : R ↪ F) (l : F) (hl : l ∉ Set.range a) :
    massStripeY1352 (k:=k) a l = Pi.single none 1 := by
  classical
  unfold massStripeY1352
  simp only [show ∀ r, a r ≠ l from fun r he => hl ⟨r,he⟩, if_false,
    Finset.sum_const_zero,add_zero]

variable [Fintype F]

/-- One choice of Y and the original mass-zero graph works at every
evaluation label. Secondary labels can share one non-primary anchor.
The physical diagonal-zero block is related by the existing shear. -/
theorem same_marker_mass_stripe_onto1352
    (a : R ↪ F) (b : R → F) (hb : ∀ r,b r ∉ Set.range a)
    (slope : F → k) (hs : Function.Injective slope) (l : F) :
    Function.Surjective (Fintype.linearCombination k (fun m : Option R =>
      m.elim (massStripeY1352 (k:=k) a l)
        (fun r => easyOriginalDivided0945 (massStripeY1352 (k:=k) a) slope id l
          (massStripeW1352 (k:=k) a b r)))) := by
  classical
  let Y := massStripeY1352 (k:=k) a
  let V := fun m : Option R => m.elim (Y l)
    (fun r => easyOriginalDivided0945 Y slope id l (massStripeW1352 (k:=k) a b r))
  have hd (r : R) : V (some r) = Pi.single (some r) 1 := by
    change easyOriginalDivided0945 Y slope id l (massStripeW1352 (k:=k) a b r) = _
    have hsum0 : easyOriginalDivided0945 Y slope id l (massStripeW1352 (k:=k) a b r) =
        ∑ j : F, (massStripeW1352 (k:=k) a b r) j • Y j := by
      unfold easyOriginalDivided0945
      apply Finset.sum_congr rfl
      intro j _
      split
      · rw [mul_one]
      · next hj => rw [div_self (sub_ne_zero.mpr fun h => hj (hs h)),mul_one]
    rw [hsum0]
    simp only [massStripeW1352,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
    have hsum (f : F) : (∑ j : F, (Pi.single f 1 : F→k) j • Y j) = Y f := by
      rw [Finset.sum_eq_single f]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    rw [hsum,hsum]
    change massStripeY1352 a (a r) - massStripeY1352 a (b r) = _
    rw [mass_stripe_primary1352 a r,mass_stripe_nonprimary1352 a (b r) (hb r)]
    abel
  change Function.Surjective (Fintype.linearCombination k V)
  rw [← span_range_eq_top_iff_surjective_fintypeLinearCombination]
  let U := Submodule.span k (Set.range V)
  have hSome (r : R) : (Pi.single (some r) 1 : Option R → k) ∈ U := by
    rw [← hd r]
    exact Submodule.subset_span ⟨some r,rfl⟩
  have hOrd : Y l ∈ U := Submodule.subset_span ⟨none,rfl⟩
  have hNone : (Pi.single none 1 : Option R → k) ∈ U := by
    by_cases hl : l ∈ Set.range a
    · obtain ⟨r,rfl⟩ := hl
      have he := U.sub_mem hOrd (hSome r)
      rw [show Y (a r)=_ from mass_stripe_primary1352 a r,add_sub_cancel_right] at he
      exact he
    · rwa [show Y l=_ from mass_stripe_nonprimary1352 a l hl] at hOrd
  have hBasis : Submodule.span k (Set.range (Pi.basisFun k (Option R))) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    have he : Pi.basisFun k (Option R) m = (Pi.single m 1 : Option R→k) := by
      ext j
      simp [Pi.basisFun_apply,Pi.single_apply]
    rw [he]
    cases m with
    | none => exact hNone
    | some r => exact hSome r
  rw [Basis.span_eq] at hBasis
  exact top_unique hBasis

#print axioms same_marker_mass_stripe_onto1352
end RectangularH3.X2
