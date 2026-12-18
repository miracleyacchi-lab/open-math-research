import Seat36Raw188
import TwoTicketNormalizedSeat188
import Seat36Order188

namespace RectangularH3.SmallWide.Split188
open Matrix RectangularH3.SmallWide.Split186 RectangularH3.SmallWide.RepChart153

def normNat {h w b : ℕ} (e : Fin b ≃ Fin h ⊕ Fin w) (D : Digits)
    (i : Fin b) (j : Fin w) : Nat :=
  match e i with
  | .inl p => digit D p.val j.val
  | .inr f => if f = j then 1 else 0

theorem normNat_cast {h w b : ℕ} (e : Fin b ≃ Fin h ⊕ Fin w) (D : Digits)
    (i : Fin b) (j : Fin w) :
    (normNat e D i j : Q) = normalizedFrame e (matrixOf D) i j := by
  unfold normNat normalizedFrame
  simp only [Matrix.submatrix_apply, id_eq]
  cases h : e i with
  | inl p => rfl
  | inr f =>
    change ((if f = j then 1 else 0 : Nat) : Q) = (1 : Matrix (Fin w) (Fin w) Q) f j
    rw [Matrix.one_apply]
    split <;> simp

def matNat {m k n : ℕ} (A : Fin m → Fin k → Nat) (B : Fin k → Fin n → Nat)
    (i : Fin m) (j : Fin n) : Nat :=
  dotNat k (fun x => A i x * B x j) % 65521

theorem matNat_cast {m k n : ℕ} (A : Fin m → Fin k → Nat) (B : Fin k → Fin n → Nat)
    (i : Fin m) (j : Fin n) :
    (matNat A B i j : Q) =
      (((fun i j => (A i j : Q)) : Matrix (Fin m) (Fin k) Q) * ((fun i j => (B i j : Q)) : Matrix (Fin k) (Fin n) Q)) i j := by
  simp only [matNat, dotNat_eq_sum, ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul, Matrix.mul_apply]

def marksNat (i : Fin 722) (j : Fin 71) : Nat := Raw.rawNat i.val j.val

theorem marksNat_cast (i : Fin 722) (j : Fin 71) :
    (marksNat i j : Q) = Raw.sharedResidues i j := rfl

def donorNat {k : ℕ} (C : TicketChart 722 71 k) (Us : Digits)
    (i : Fin C.l) (j : Fin C.n) : Nat :=
  matNat (fun n => marksNat (C.owner n)) (normNat C.es Us) j i

theorem donorNat_cast {k : ℕ} (C : TicketChart 722 71 k) (Us : Digits)
    (i : Fin C.l) (j : Fin C.n) :
    (donorNat C Us i j : Q) =
      (Raw.sharedResidues.submatrix C.owner id * normalizedFrame C.es (matrixOf Us))ᵀ i j := by
  simp only [donorNat, matNat_cast, Matrix.transpose_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    id_eq, marksNat_cast, normNat_cast]

def tailNat {k : ℕ} (C : TicketChart 722 71 k) (Ud : Digits) (i : Fin C.e) (j : Fin C.d) : Nat :=
  normNat C.ed Ud (C.earlier i) j

theorem tailNat_cast {k : ℕ} (C : TicketChart 722 71 k) (Ud : Digits) (i : Fin C.e) (j : Fin C.d) :
    (tailNat C Ud i j : Q) =
      ((normalizedFrame C.ed (matrixOf Ud)).submatrix C.earlier id) i j := normNat_cast _ _ _ _

def ticketNat {k : ℕ} (C : TicketChart 722 71 k) (Ud Ut : Digits)
    (i : Fin k) (j : Fin 71) : Nat :=
  matNat (fun i x => matNat (fun x => normNat C.ed Ud (C.core x)) (normNat C.et Ut) x i)
    (fun x => marksNat (C.owner (C.core x))) i j

noncomputable def ticketNorm {k : ℕ} (C : TicketChart 722 71 k) (Ud Ut : Digits) :
    Matrix (Fin k) (Fin 71) Q :=
  (((normalizedFrame C.ed (matrixOf Ud)).submatrix C.core id *
    normalizedFrame C.et (matrixOf Ut))ᵀ * Raw.sharedResidues.submatrix (C.owner ∘ C.core) id)

theorem ticketNat_cast {k : ℕ} (C : TicketChart 722 71 k) (Ud Ut : Digits)
    (i : Fin k) (j : Fin 71) :
    (ticketNat C Ud Ut i j : Q) = ticketNorm C Ud Ut i j := by
  simp only [ticketNat, ticketNorm, matNat_cast, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, Function.comp_apply, id_eq, marksNat_cast, normNat_cast]
#print axioms normNat_cast
#print axioms matNat_cast
#print axioms donorNat_cast
#print axioms tailNat_cast
#print axioms ticketNat_cast
end RectangularH3.SmallWide.Split188
