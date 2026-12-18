import Seat36NatExpr188
import Seat37Coordinates194

namespace RectangularH3.SmallWide.Split188.Seat37
open Matrix RectangularH3.SmallWide.Split186 RectangularH3.SmallWide.RepChart153

/-- Extra completion labels are outside all five shared chart inputs. -/
def rawNat (i j : Nat) : Nat :=
  if 548 ≤ i ∧ i < 558 then digit extraRows (i-548) j else Raw.rawNat i j

def sharedY : Matrix (Fin 722) (Fin 71) ℤ := fun i j => rawNat i.val j.val
def sharedResidues : Matrix (Fin 722) (Fin 71) Q := fun i j => rawNat i.val j.val

theorem reduction : sharedY.map (Int.castRingHom Q) = sharedResidues := by
  ext i j
  simp [sharedY,sharedResidues]

theorem rows_unchanged {m : ℕ} (rows : Fin m → Fin 722)
    (hout : ∀ i, ¬(548 ≤ (rows i).val ∧ (rows i).val < 558)) :
    sharedResidues.submatrix rows id = Raw.sharedResidues.submatrix rows id := by
  ext i j
  change (rawNat (rows i).val j.val : Q) = (Raw.rawNat (rows i).val j.val : Q)
  rw [rawNat, if_neg (hout i)]

theorem receiver_unchanged :
    sharedResidues.submatrix Seat36.receiver id = Raw.sharedResidues.submatrix Seat36.receiver id :=
  rows_unchanged _ (by intro i; exact fun h => by have hi := i.isLt; change 548 ≤ 42+i.val ∧ 42+i.val < 558 at h; omega)

theorem owner16_unchanged :
    sharedResidues.submatrix ticket16.owner id = Raw.sharedResidues.submatrix ticket16.owner id :=
  rows_unchanged _ (by intro i; exact fun h => by change 548 ≤ 679+i.val ∧ 679+i.val < 558 at h; omega)

theorem owner15_unchanged :
    sharedResidues.submatrix ticket15.owner id = Raw.sharedResidues.submatrix ticket15.owner id :=
  rows_unchanged _ (by intro i; exact fun h => by change 548 ≤ 637+i.val ∧ 637+i.val < 558 at h; omega)

theorem succ16_unchanged :
    sharedResidues.submatrix ticket16.succ id = Raw.sharedResidues.submatrix ticket16.succ id :=
  rows_unchanged _ (by intro i; exact fun h => by have hi : i.val < 42 := i.isLt; change 548 ≤ i.val ∧ i.val < 558 at h; omega)

theorem succ15_unchanged :
    sharedResidues.submatrix ticket15.succ id = Raw.sharedResidues.submatrix ticket15.succ id :=
  rows_unchanged _ (by intro i; exact fun h => by change 548 ≤ 679+i.val ∧ 679+i.val < 558 at h; omega)

theorem ticket_eval_congr {R : Type*} [CommRing R] {r b k : ℕ}
    (C : TicketChart r b k) (X Y : Matrix (Fin r) (Fin b) R)
    (hO : X.submatrix C.owner id = Y.submatrix C.owner id)
    (hS : X.submatrix C.succ id = Y.submatrix C.succ id) : C.eval X = C.eval Y := by
  have hCore : X.submatrix (C.owner ∘ C.core) id = Y.submatrix (C.owner ∘ C.core) id :=
    congrArg (fun A : Matrix (Fin C.n) (Fin b) R => A.submatrix C.core id) hO
  unfold TicketChart.eval ticketRows
  rw [hO,hS,hCore]

theorem eval16_unchanged : ticket16.eval sharedResidues = ticket16.eval Raw.sharedResidues :=
  ticket_eval_congr _ _ _ owner16_unchanged succ16_unchanged
theorem eval15_unchanged : ticket15.eval sharedResidues = ticket15.eval Raw.sharedResidues :=
  ticket_eval_congr _ _ _ owner15_unchanged succ15_unchanged

#print axioms eval16_unchanged
#print axioms eval15_unchanged
end RectangularH3.SmallWide.Split188.Seat37
