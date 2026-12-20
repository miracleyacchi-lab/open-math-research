import OuterNearStandingBands

namespace RectangularH3.PaperOuter44.Receiver
open RectangularH3.Packet
noncomputable section
variable {I W : Type} [Fintype I] {M b n : ℕ}

/-- Explicit physical full-owner list: selected standing bands, then
independent middle coordinates outside the donor's coordinate span. -/
def literalFullOwner (e : NearSites I W ↪ Fin M) (B : Fin M ↪ Fin b)
    (C : Fin n ↪ Fin b) : W ⊕ Fin n → Coords b :=
  Sum.elim (standingBand e B) (fun j => axis (C j))

theorem literal_full_owner_independent
    (e : NearSites I W ↪ Fin M) (B : Fin M ↪ Fin b) (C : Fin n ↪ Fin b)
    (hBC : ∀ j k, B j ≠ C k) (i : I) :
    LinearIndependent ℂ (literalFullOwner e B C) := by
  classical
  have hband (w : W) (j : Fin n) : standingBand e B w (C j)=0 := by
    simp [standingBand,Finset.sum_apply,axis,hBC]
  rw [linearIndependent_iff']
  intro s f hs q hq
  cases q with
  | inl w =>
    let j := B (e (.inl (.inr (w,i))))
    have h := congrFun hs j
    have hval (u : W ⊕ Fin n) : literalFullOwner e B C u j =
        if u=.inl w then 1 else 0 := by
      cases u with
      | inl z =>
        simpa only [literalFullOwner,Sum.elim_inl,Sum.inl.injEq,j] using
          standing_band_private e B z w i
      | inr z =>
        simp [literalFullOwner,axis,j,Ne.symm (hBC (e (.inl (.inr (w,i)))) z)]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hval,mul_ite,
      mul_one,mul_zero,Pi.zero_apply] at h
    simpa [hq] using h
  | inr j =>
    have h := congrFun hs (C j)
    have hval (u : W ⊕ Fin n) : literalFullOwner e B C u (C j) =
        if u=.inr j then 1 else 0 := by
      cases u with
      | inl w => simp [literalFullOwner,hband]
      | inr k => simp [literalFullOwner,axis,C.injective.eq_iff]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hval,mul_ite,
      mul_one,mul_zero,Pi.zero_apply] at h
    simpa [hq] using h

#print axioms literal_full_owner_independent
end
end RectangularH3.PaperOuter44.Receiver
