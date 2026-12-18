import SplitNested158
import NearRepRawSource153
import SplitKernelCompare157

/-! The exact polynomial donor and nested frames span their entire
physical kernels.  The comparison with another certified basis can
therefore use the existing basis-invariance theorem rather than any
individual finite rank replay. -/
namespace RectangularH3.SmallWide.Split158
open RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.RepChart153 Matrix LinearMap
open scoped Matrix
noncomputable section

variable {R : Type*} [CommRing R] {m k d h t : ℕ}

theorem clearedDonor_rawKernelFrame (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin k) R) (want : Fin d → R) :
    clearedDonor E Y want = (rawKernelFrame Yᵀ E.symm).mulVec want := by
  let A := Y.submatrix (inPart E) _root_.id
  let B := Y.submatrix (outPart E) _root_.id
  have hA : pivotLeft Yᵀ E.symm=Aᵀ := rfl
  have hB : pivotRight Yᵀ E.symm=Bᵀ := rfl
  unfold rawKernelFrame
  rw [hA,hB]
  funext i
  obtain ⟨i,rfl⟩ := E.surjective i
  have h (l : Fin k ⊕ Fin d) :
      ((pivotKernel Aᵀ Bᵀ).submatrix E.symm _root_.id).mulVec want (E l) =
        (pivotKernel Aᵀ Bᵀ).mulVec want l := by
    simp only [Matrix.mulVec,Matrix.submatrix_apply,E.symm_apply_apply,id_eq]
  rw [h]
  cases i with
  | inl u =>
    have he : clearedDonor E Y want (E (.inl u)) =
        -(vecMul (vecMul want B) A.adjugate) u := by
      change clearedKernel A B want (E.symm (E (.inl u)))=_
      rw [E.symm_apply_apply]
      rfl
    have hf := congrFun (Matrix.fromRows_mulVec (-((Aᵀ).adjugate*Bᵀ))
      ((Aᵀ).det • (1 : Matrix (Fin d) (Fin d) R)) want) (Sum.inl u)
    change (pivotKernel Aᵀ Bᵀ).mulVec want (.inl u)=(-((Aᵀ).adjugate*Bᵀ)).mulVec want u at hf
    rw [he,hf,Matrix.neg_mulVec,vecMul_vecMul,← Matrix.vecMul_transpose ((Aᵀ).adjugate*Bᵀ),
      Matrix.transpose_mul,Matrix.adjugate_transpose,Matrix.transpose_transpose,Matrix.transpose_transpose]
    rfl
  | inr u =>
    have he : clearedDonor E Y want (E (.inr u)) = A.det * want u := by
      change clearedKernel A B want (E.symm (E (.inr u)))=_
      rw [E.symm_apply_apply]
      rfl
    have hf := congrFun (Matrix.fromRows_mulVec (-((Aᵀ).adjugate*Bᵀ))
      ((Aᵀ).det • (1 : Matrix (Fin d) (Fin d) R)) want) (Sum.inr u)
    change (pivotKernel Aᵀ Bᵀ).mulVec want (.inr u)=
      (((Aᵀ).det • (1 : Matrix (Fin d) (Fin d) R)).mulVec want) u at hf
    rw [he,hf,Matrix.smul_mulVec,Matrix.one_mulVec,det_transpose]
    rfl

theorem donorFrame_is_rawKernelFrame (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin k) R) :
    (donorFrame E Y)ᵀ = rawKernelFrame Yᵀ E.symm := by
  ext i j
  change clearedDonor E Y (Pi.single j 1) i = _
  rw [clearedDonor_rawKernelFrame,Matrix.mulVec_single_one]
  rfl

variable {F : Type*} [Field F]

theorem donorFrame_exact (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin k) F) (hE : (Y.submatrix (inPart E) _root_.id).det≠0) :
    Function.Injective ((donorFrame E Y)ᵀ).mulVec ∧
      LinearMap.range ((donorFrame E Y)ᵀ).mulVecLin = LinearMap.ker Yᵀ.mulVecLin := by
  rw [donorFrame_is_rawKernelFrame]
  apply rawKernelFrame_exact
  have hEq : pivotLeft Yᵀ E.symm=(Y.submatrix (inPart E) _root_.id)ᵀ := rfl
  rwa [hEq,det_transpose]

def restrictEarlier (earlier : Fin h → Fin m) : (Fin m → F) →ₗ[F] (Fin h → F) where
  toFun v := v ∘ earlier
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem earlierFrame_map_comp (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin k) F) (earlier : Fin h → Fin m) :
    ((earlierFrame E Y earlier)ᵀ).mulVecLin =
      (restrictEarlier earlier).comp ((donorFrame E Y)ᵀ).mulVecLin := rfl

/-- After the nested step the full label frame is exactly the physical
donor kernel with the genuine earlier-tail entries zeroed. This is not
a separate coefficient frame picked to suit the receiving projection. -/
theorem nestedDonor_frame_exact (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin k) F) (earlier : Fin h → Fin m) (T : Fin h ⊕ Fin t ≃ Fin d)
    (hE : (Y.submatrix (inPart E) _root_.id).det≠0)
    (hT : ((earlierFrame E Y earlier).submatrix (inPart T) _root_.id).det≠0) :
    let W := ((donorFrame E Y)ᵀ).mulVecLin
    let N := ((donorFrame T (earlierFrame E Y earlier))ᵀ).mulVecLin
    (W.comp N).range = (Yᵀ.mulVecLin.ker ⊓ (restrictEarlier earlier).ker : Submodule F (Fin m → F)) := by
  let W := ((donorFrame E Y)ᵀ).mulVecLin
  let N := ((donorFrame T (earlierFrame E Y earlier))ᵀ).mulVecLin
  have hn : N.range = ((restrictEarlier earlier).comp W).ker := by
    rw [← earlierFrame_map_comp E Y earlier]
    exact (donorFrame_exact T (earlierFrame E Y earlier) hT).2
  change (W.comp N).range = _
  rw [RectangularH3.SmallWide.Split157.nested_range (restrictEarlier earlier) W N hn]
  exact congrArg (fun S => S ⊓ (restrictEarlier earlier).ker) (donorFrame_exact E Y hE).2

theorem nestedDonor_is_nestedFrame (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin k) F) (earlier : Fin h → Fin m) (T : Fin h ⊕ Fin t ≃ Fin d)
    (want : Fin t → F) :
    nestedDonor E Y earlier T want =
      (((donorFrame E Y)ᵀ).mulVecLin.comp ((donorFrame T (earlierFrame E Y earlier))ᵀ).mulVecLin) want := by
  change vecMul (clearedDonor T (earlierFrame E Y earlier) want) (donorFrame E Y) =
    ((donorFrame E Y)ᵀ).mulVec (((donorFrame T (earlierFrame E Y earlier))ᵀ).mulVec want)
  rw [donorFrame_is_rawKernelFrame T,← clearedDonor_rawKernelFrame,
    ← Matrix.vecMul_transpose ((donorFrame E Y)ᵀ),Matrix.transpose_transpose]

#print axioms nestedDonor_frame_exact
#print axioms nestedDonor_is_nestedFrame
end
end RectangularH3.SmallWide.Split158
