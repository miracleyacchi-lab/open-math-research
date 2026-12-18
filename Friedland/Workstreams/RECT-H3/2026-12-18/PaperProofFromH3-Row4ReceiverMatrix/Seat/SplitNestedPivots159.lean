import SplitNested158

namespace RectangularH3.SmallWide.Split159
open Matrix RectangularH3.Packet RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open scoped Matrix

variable {F : Type*} [Field F] {m k d h t : ℕ}

/-- If earlier tail labels are included among the first frame's free
coordinates, the prescribed second pivot is a nonzero scalar identity.
It is not a second independently tested numerical rank condition. -/
theorem earlier_pivot_scalar (Y : Matrix (Fin m) (Fin k) F)
    (E : Fin k ⊕ Fin d ≃ Fin m) (T : Fin h ⊕ Fin t ≃ Fin d)
    (earlier : Fin h → Fin m)
    (he : ∀ j, earlier j=outPart E (inPart T j)) :
    (earlierFrame E Y earlier).submatrix (inPart T) id =
      ((Y.submatrix (inPart E) id).det : F) • (1 : Matrix (Fin h) (Fin h) F) := by
  classical
  ext p q
  change clearedDonor E Y (Pi.single (inPart T p) 1) (earlier q) = _
  rw [he,clearedDonor_values]
  change (Y.submatrix (inPart E) id).det * (Pi.single (inPart T p) (1:F) : Fin d → F) (inPart T q)
    = (Y.submatrix (inPart E) id).det * (1 : Matrix (Fin h) (Fin h) F) p q
  by_cases hpq : p=q
  · subst q
    simp
  · have hn : inPart T q≠inPart T p := by
      intro H
      apply hpq
      exact (Sum.inl.inj (T.injective H)).symm
    rw [Pi.single_eq_of_ne hn]
    simp [hpq]

theorem earlier_pivot_ne (Y : Matrix (Fin m) (Fin k) F)
    (E : Fin k ⊕ Fin d ≃ Fin m) (T : Fin h ⊕ Fin t ≃ Fin d)
    (earlier : Fin h → Fin m)
    (he : ∀ j, earlier j=outPart E (inPart T j))
    (hd : (Y.submatrix (inPart E) id).det≠0) :
    ((earlierFrame E Y earlier).submatrix (inPart T) id).det≠0 := by
  rw [earlier_pivot_scalar Y E T earlier he,Matrix.det_smul,Matrix.det_one,mul_one]
  exact pow_ne_zero _ hd

#print axioms earlier_pivot_ne
end RectangularH3.SmallWide.Split159
