import TwoTicketNormalize188

namespace RectangularH3.SmallWide.Split186
open Matrix RectangularH3.SmallWide.RepChart153
noncomputable section

theorem normalized_condition_smul {F K N D : Type*} [Field F] [Fintype K]
    (A : Matrix K N F) (e : N ≃ K ⊕ D) (U : Matrix K D F) (x : F)
    (h : pivotLeft A e * U = -pivotRight A e) :
    pivotLeft (x • A) e * U = -pivotRight (x • A) e := by
  change (x • pivotLeft A e) * U = -(x • pivotRight A e)
  rw [Matrix.smul_mul,h,smul_neg]

theorem pivot_nonzero_smul {F K N D : Type*} [Field F] [Fintype K] [DecidableEq K]
    (A : Matrix K N F) (e : N ≃ K ⊕ D) {x : F}
    (hx : x ≠ 0) (h : (pivotLeft A e).det ≠ 0) :
    (pivotLeft (x • A) e).det ≠ 0 := by
  change (x • pivotLeft A e).det ≠ 0
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hx) h

/-- All three charts are checked only on normalized inputs. The literal
ticket is a nonzero scalar multiple, including when the successor is
another donor's owner. The common Y remains untouched. -/
theorem ticketRows_normalized {F : Type*} [Field F] {r b n s l d e k t : ℕ}
    (Y : Matrix (Fin r) (Fin b) F)
    (owner : Fin n → Fin r) (succ : Fin s → Fin r)
    (es : Fin b ≃ Fin s ⊕ Fin l)
    (ed : Fin n ≃ Fin l ⊕ Fin d)
    (et : Fin d ≃ Fin e ⊕ Fin k)
    (earlier : Fin e → Fin n) (core : Fin t → Fin n)
    (Us : Matrix (Fin s) (Fin l) F)
    (Ud : Matrix (Fin l) (Fin d) F)
    (Ut : Matrix (Fin e) (Fin k) F)
    (hs : pivotLeft (Y.submatrix succ id) es * Us = -pivotRight (Y.submatrix succ id) es)
    (hds : (pivotLeft (Y.submatrix succ id) es).det ≠ 0)
    (hd : let A := (Y.submatrix owner id * normalizedFrame es Us)ᵀ
      pivotLeft A ed * Ud = -pivotRight A ed)
    (hdd : (pivotLeft (Y.submatrix owner id * normalizedFrame es Us)ᵀ ed).det ≠ 0)
    (ht : let A := (normalizedFrame ed Ud).submatrix earlier id
      pivotLeft A et * Ut = -pivotRight A et)
    (hdt : (pivotLeft ((normalizedFrame ed Ud).submatrix earlier id) et).det ≠ 0) :
    ∃ α : F, α ≠ 0 ∧ ticketRows Y owner succ es ed et earlier core =
      α • (((normalizedFrame ed Ud).submatrix core id * normalizedFrame et Ut)ᵀ *
        Y.submatrix (owner ∘ core) id) := by
  let A := (Y.submatrix owner id * normalizedFrame es Us)ᵀ
  let B := (normalizedFrame ed Ud).submatrix earlier id
  let q := (pivotLeft (Y.submatrix succ id) es).det
  let v := (pivotLeft (q • A) ed).det
  let w := (pivotLeft (v • B) et).det
  have hd' : rawKernelFrame (q • A) ed = v • normalizedFrame ed Ud :=
    rawKernelFrame_of_normalized _ _ _ (normalized_condition_smul A ed Ud q hd)
  have ht' : rawKernelFrame (v • B) et = w • normalizedFrame et Ut :=
    rawKernelFrame_of_normalized _ _ _ (normalized_condition_smul B et Ut v ht)
  have hv : v ≠ 0 := pivot_nonzero_smul A ed hds hdd
  have hw : w ≠ 0 := pivot_nonzero_smul B et hv hdt
  refine ⟨v*w,mul_ne_zero hv hw,?_⟩
  unfold ticketRows
  dsimp only
  rw [rawKernelFrame_of_normalized _ _ _ hs, Matrix.mul_smul, Matrix.transpose_smul]
  change ((((rawKernelFrame (q • A) ed).submatrix core id) *
    rawKernelFrame ((rawKernelFrame (q • A) ed).submatrix earlier id) et)ᵀ *
    Y.submatrix (owner ∘ core) id) = _
  rw [hd']
  change (((v • (normalizedFrame ed Ud).submatrix core id) *
    rawKernelFrame (v • B) et)ᵀ * Y.submatrix (owner ∘ core) id) = _
  simp only [ht',Matrix.smul_mul,Matrix.mul_smul,Matrix.transpose_smul,smul_smul]
  rw [mul_comm w v]

#print axioms ticketRows_normalized

end
end RectangularH3.SmallWide.Split186
