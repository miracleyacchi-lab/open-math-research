import Mathlib.LinearAlgebra.Matrix.Adjugate
import PacketSpark

/-! Fraction-free paired donor kernel coordinates.  Over a polynomial
ring every output is a polynomial in the actual common raw chart.
No independently chosen rational coefficients are introduced for
different receivers. -/
namespace RectangularH3.SmallWide.Split154
open RectangularH3.Packet Matrix

variable {R : Type*} [CommRing R] {m k d : ℕ}

def clearedKernel (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin d) (Fin k) R)
    (want : Fin d → R) : Fin k ⊕ Fin d → R :=
  Sum.elim (-(vecMul (vecMul want B) A.adjugate)) (A.det • want)

theorem clearedKernel_killed (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin d) (Fin k) R)
    (want : Fin d → R) :
    vecMul (clearedKernel A B want ∘ Sum.inl) A +
      vecMul (clearedKernel A B want ∘ Sum.inr) B = 0 := by
  change vecMul (-(vecMul (vecMul want B) A.adjugate)) A +
      vecMul (A.det • want) B=0
  rw [neg_vecMul,vecMul_vecMul,adjugate_mul,vecMul_smul,vecMul_one,smul_vecMul,neg_add_cancel]

def clearedDonor (E : Fin k ⊕ Fin d ≃ Fin m) (Y : Matrix (Fin m) (Fin k) R)
    (want : Fin d → R) : Fin m → R :=
  clearedKernel (Y.submatrix (inPart E) id) (Y.submatrix (outPart E) id) want ∘ E.symm

theorem clearedDonor_values (E : Fin k ⊕ Fin d ≃ Fin m) (Y : Matrix (Fin m) (Fin k) R)
    (want : Fin d → R) (j : Fin d) :
    clearedDonor E Y want (outPart E j) = (Y.submatrix (inPart E) id).det * want j := by
  change clearedKernel (Y.submatrix (inPart E) id) (Y.submatrix (outPart E) id) want
    (E.symm (E (.inr j))) = _
  rw [E.symm_apply_apply]
  rfl

theorem clearedDonor_killed (E : Fin k ⊕ Fin d ≃ Fin m) (Y : Matrix (Fin m) (Fin k) R)
    (want : Fin d → R) : vecMul (clearedDonor E Y want) Y=0 := by
  funext j
  change (∑ i, clearedDonor E Y want i * Y i j) = 0
  rw [← E.sum_comp,Fintype.sum_sum_type]
  let A := Y.submatrix (inPart E) id
  let B := Y.submatrix (outPart E) id
  have h := congrFun (clearedKernel_killed A B want) j
  change (∑ i : Fin k, clearedKernel A B want (.inl i) * Y (E (.inl i)) j) +
    (∑ i : Fin d, clearedKernel A B want (.inr i) * Y (E (.inr i)) j) = 0 at h
  simpa only [clearedDonor,Function.comp_apply,E.symm_apply_apply] using h

/-- Row-vector products commute with evaluating the polynomial source. -/
theorem map_vecMul_cleared {S : Type*} [CommRing S] (φ : R →+* S)
    {I J : Type*} [Fintype I] (u : I → R) (B : Matrix I J R) :
    φ ∘ vecMul u B = vecMul (φ ∘ u) (B.map φ) := by
  funext j
  simp only [Function.comp_apply,Matrix.vecMul,dotProduct,map_sum,map_mul,Matrix.map_apply]

theorem clearedKernel_specialize {S : Type*} [CommRing S] (φ : R →+* S)
    (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin d) (Fin k) R) (want : Fin d → R) :
    φ ∘ clearedKernel A B want =
      clearedKernel (A.map φ) (B.map φ) (φ ∘ want) := by
  funext t
  cases t with
  | inl i =>
    change φ (-(vecMul (vecMul want B) A.adjugate) i) =
      -(vecMul (vecMul (φ ∘ want) (B.map φ)) (A.map φ).adjugate) i
    rw [map_neg]
    congr 1
    have hm : A.adjugate.map φ = (A.map φ).adjugate := by
      simpa only [RingHom.mapMatrix_apply] using φ.map_adjugate A
    rw [← hm]
    calc
      _ = vecMul (φ ∘ vecMul want B) (A.adjugate.map φ) i :=
        congrFun (map_vecMul_cleared φ (vecMul want B) A.adjugate) i
      _ = _ := by rw [map_vecMul_cleared φ want B]
  | inr j =>
    change φ (A.det * want j) = (A.map φ).det * φ (want j)
    rw [map_mul,φ.map_det]
    rfl

/-- A polynomial right annihilator of [A B], scaled by det A.
The right part is a scalar identity, so off det A it is a full
quotient rather than an arbitrary rank-deficient projection. -/
def clearedHead (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin k) (Fin d) R) :
    Matrix (Fin k ⊕ Fin d) (Fin d) R :=
  Sum.elim (-(A.adjugate*B)) (A.det • (1 : Matrix (Fin d) (Fin d) R))

theorem clearedHead_killed (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin k) (Fin d) R) :
    A * (clearedHead A B).submatrix Sum.inl id +
    B * (clearedHead A B).submatrix Sum.inr id=0 := by
  change A * (-(A.adjugate*B)) + B * (A.det • (1 : Matrix (Fin d) (Fin d) R))=0
  rw [Matrix.mul_neg,← Matrix.mul_assoc,mul_adjugate,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,neg_add_cancel]

#print axioms clearedDonor_killed
#print axioms clearedKernel_specialize
#print axioms clearedHead_killed
end RectangularH3.SmallWide.Split154
