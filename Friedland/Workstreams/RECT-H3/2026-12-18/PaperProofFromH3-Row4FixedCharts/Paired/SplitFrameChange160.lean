import SplitNested158

namespace RectangularH3.SmallWide.Split160
open Matrix RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158
noncomputable section

variable {F : Type*} [CommRing F] {m k d : ℕ}

theorem clearedKernel_change (A : Matrix (Fin k) (Fin k) F)
    (B : Matrix (Fin d) (Fin k) F) (C : Matrix (Fin k) (Fin k) F)
    (want : Fin d → F) :
    clearedKernel (A*C) (B*C) want = C.det • clearedKernel A B want := by
  funext x
  cases x with
  | inl i =>
    have he : vecMul (vecMul want (B*C)) (A*C).adjugate =
        C.det • vecMul (vecMul want B) A.adjugate := by
      calc
        _ = vecMul (vecMul (vecMul want B) C) (C.adjugate*A.adjugate) := by
          rw [Matrix.adjugate_mul_distrib, Matrix.vecMul_vecMul want B C]
        _ = vecMul (vecMul (vecMul want B) (C*C.adjugate)) A.adjugate := by
          rw [← Matrix.vecMul_vecMul,Matrix.vecMul_vecMul (vecMul want B)]
        _ = _ := by
          rw [Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one, Matrix.smul_vecMul]
    change (-(vecMul (vecMul want (B*C)) (A*C).adjugate)) i =
      (C.det • (-(vecMul (vecMul want B) A.adjugate))) i
    rw [he,smul_neg]
  | inr i =>
    change (A*C).det * want i = C.det * (A.det*want i)
    rw [Matrix.det_mul,mul_comm A.det,mul_assoc]

/-- Exact scalar change of each fixed physical kernel coefficient row,
not only equality of spans after independently changing bases. -/
theorem donorFrame_change (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin k) F) (C : Matrix (Fin k) (Fin k) F) :
    donorFrame E (Y*C) = C.det • donorFrame E Y := by
  ext i j
  change clearedKernel ((Y*C).submatrix (inPart E) id)
    ((Y*C).submatrix (outPart E) id) (Pi.single i 1) (E.symm j) = _
  have hin : (Y*C).submatrix (inPart E) id=Y.submatrix (inPart E) id*C := rfl
  have hout : (Y*C).submatrix (outPart E) id=Y.submatrix (outPart E) id*C := rfl
  rw [hin,hout,clearedKernel_change]
  rfl

#print axioms donorFrame_change
end
end RectangularH3.SmallWide.Split160
