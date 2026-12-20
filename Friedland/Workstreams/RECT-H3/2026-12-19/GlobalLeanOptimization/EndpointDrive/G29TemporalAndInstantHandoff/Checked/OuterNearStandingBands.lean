import OuterNearCollisionSites

namespace RectangularH3.PaperOuter44.Receiver
open RectangularH3.Packet
noncomputable section
variable {I W : Type} [Fintype I] [Fintype W] {M b n : ℕ}

omit [Fintype W] in
/-- The actual full-owner standing vectors are distinguished by private
coordinates in the original middle space. -/
theorem standing_band_private [DecidableEq W] (e : NearSites I W ↪ Fin M) (B : Fin M ↪ Fin b)
    (w q : W) (i : I) :
    standingBand e B w (B (e (.inl (.inr (q,i))))) = if w=q then 1 else 0 := by
  classical
  by_cases h : w=q
  · subst q
    simp [standingBand,Finset.sum_apply,axis,B.injective.eq_iff,e.injective.eq_iff]
  · simp [standingBand,Finset.sum_apply,axis,B.injective.eq_iff,e.injective.eq_iff,h]

omit [Fintype W] in
theorem standing_bands_independent (e : NearSites I W ↪ Fin M) (B : Fin M ↪ Fin b)
    (i : I) : LinearIndependent ℂ (standingBand e B) := by
  classical
  rw [linearIndependent_iff']
  intro s f hs q hq
  have h := congrFun hs (B (e (.inl (.inr (q,i)))))
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,standing_band_private,
    mul_ite,mul_one,mul_zero] at h
  simpa [hq] using h

omit [Fintype W] in
/-- The ordinary cancellation coefficients are the genuine single
standing owner column, with coefficient minus one. -/
theorem literal_full_owner_charge (e : NearSites I W ↪ Fin M) (B : Fin M ↪ Fin b)
    (f : W ↪ Fin n) (Y : Fin n → Coords b)
    (hY : ∀ w, Y (f w)=standingBand e B w) (w : W) :
    (∑ j, collisionWeight (literalSites e) w j • axis (B j)) +
      (∑ j, (if j=f w then (-1:ℂ) else 0) • Y j)=0 := by
  have h : (∑ j : Fin n, (if j=f w then (-1:ℂ) else 0) • Y j) =
      (-standingBand e B w) := by simp [ite_smul,hY]
  rw [h]
  exact literal_band_charge e B w

#print axioms standing_bands_independent
#print axioms literal_full_owner_charge
end
end RectangularH3.PaperOuter44.Receiver
