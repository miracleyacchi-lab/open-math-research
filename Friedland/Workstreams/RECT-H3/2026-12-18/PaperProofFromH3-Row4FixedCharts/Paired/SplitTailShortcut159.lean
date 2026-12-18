import SplitNested158

namespace RectangularH3.SmallWide.Split158
open RectangularH3.Packet RectangularH3.SmallWide.Split154 Matrix

variable {R : Type*} [CommRing R]
variable {m k d h t : ℕ}

/-- At a selected donor coordinate the fraction-free frame is a scalar
coordinate vector. No arithmetic involving an arbitrary raw matrix. -/
private theorem donorFrame_selected (E : Fin k ⊕ Fin d ≃ Fin m) (Y : Matrix (Fin m) (Fin k) R)
    (s j : Fin d) :
    donorFrame E Y s (outPart E j) = (Y.submatrix (inPart E) id).det * (Pi.single s (1:R) : Fin d → R) j :=
  clearedDonor_values E Y _ j

/-- Align the first selected donor coordinates with the actual earlier
tails. Their second pivot matrix is a scaled identity and the lower
block is identically zero, without any additional minor certificate. -/
private theorem aligned_earlier_blocks (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin k) R) (T : Fin h ⊕ Fin t ≃ Fin d) :
    let C := earlierFrame E Y (outPart E ∘ inPart T)
    C.submatrix (inPart T) id = (Y.submatrix (inPart E) id).det • (1 : Matrix (Fin h) (Fin h) R) ∧
    C.submatrix (outPart T) id = 0 := by
  constructor
  · ext i j
    change donorFrame E Y (inPart T i) (outPart E (inPart T j))=_
    rw [donorFrame_selected,Matrix.smul_apply,smul_eq_mul]
    by_cases hij : i=j
    · subst j
      simp
    · have he : inPart T j≠inPart T i := fun hn =>
        hij (Sum.inl.inj (T.injective hn)).symm
      rw [Pi.single_eq_of_ne he]
      simp [hij]
  · ext i j
    change donorFrame E Y (outPart T i) (outPart E (inPart T j))=0
    rw [donorFrame_selected]
    have he : inPart T j≠outPart T i := fun hn => nomatch T.injective hn
    simp [Pi.single_eq_of_ne he]

private theorem aligned_earlier_determinant (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin k) R) (T : Fin h ⊕ Fin t ≃ Fin d) :
    ((earlierFrame E Y (outPart E ∘ inPart T)).submatrix (inPart T) id).det =
      (Y.submatrix (inPart E) id).det ^ h := by
  rw [(aligned_earlier_blocks E Y T).1,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one]

/-- With that chart, the true nested polynomial is just a scalar times
one already available donor row. The identity also holds at zero
determinant, so the simplification commutes with all specializations. -/
theorem aligned_nested_single (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin k) R) (T : Fin h ⊕ Fin t ≃ Fin d) (j : Fin t) :
    nestedDonor E Y (outPart E ∘ inPart T) T (Pi.single j 1) =
      ((Y.submatrix (inPart E) id).det ^ h) • donorFrame E Y (outPart T j) := by
  let C := earlierFrame E Y (outPart E ∘ inPart T)
  let δ := (Y.submatrix (inPart E) id).det ^ h
  have hw : clearedDonor T C (Pi.single j 1) = Pi.single (outPart T j) δ := by
    funext z
    obtain ⟨u,rfl⟩ := T.surjective z
    cases u with
    | inl i =>
      have he : inPart T i≠outPart T j := fun hn => nomatch T.injective hn
      change clearedKernel (C.submatrix (inPart T) id) (C.submatrix (outPart T) id)
          (Pi.single j 1) (T.symm (T (.inl i))) = (Pi.single (outPart T j) δ : Fin d → R) (inPart T i)
      rw [T.symm_apply_apply,(aligned_earlier_blocks E Y T).2,Pi.single_eq_of_ne he]
      simp [clearedKernel]
    | inr i =>
      change clearedDonor T C (Pi.single j 1) (outPart T i) =
        (Pi.single (outPart T j) δ : Fin d → R) (outPart T i)
      rw [clearedDonor_values,aligned_earlier_determinant]
      by_cases hij : i=j
      · subst i
        simp [δ]
      · have he : outPart T i≠outPart T j := fun hn => hij (Sum.inr.inj (T.injective hn))
        simp [Pi.single_eq_of_ne hij,Pi.single_eq_of_ne he]
  unfold nestedDonor
  rw [hw]
  funext k
  change ∑ i, (Pi.single (outPart T j) δ : Fin d → R) i * donorFrame E Y i k =
    δ * donorFrame E Y (outPart T j) k
  rw [Finset.sum_eq_single (outPart T j)]
  · simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,zero_mul]
  · simp

#print axioms aligned_nested_single
end RectangularH3.SmallWide.Split158

