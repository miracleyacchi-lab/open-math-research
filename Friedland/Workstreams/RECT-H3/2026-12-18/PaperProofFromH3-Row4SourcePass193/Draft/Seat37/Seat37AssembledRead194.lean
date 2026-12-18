import Seat37Tail15Bind194
import Seat37Tail16Bind194
import Seat36ChartReceiver188

namespace RectangularH3.SmallWide.Split188.Seat37
open Matrix RectangularH3.SmallWide.Split186

def orderNat (i : Fin 29) (j : Fin 71) : Nat :=
  match order i with
  | .inl u => rawNat (pure u).val j.val
  | .inr (.inl u) => digit normalTicket16 u.val j.val
  | .inr (.inr u) => digit normalTicket15 u.val j.val

set_option maxHeartbeats 5000000 in
private theorem checkOrder : ∀ i : Fin 29, ∀ j : Fin 71,
    orderNat i j = digit normalRows i.val j.val := by decide +kernel

theorem assembledRows :
    (Matrix.fromRows (sharedResidues.submatrix pure id)
      (Matrix.fromRows (ticketNorm ticket16 Donor16.upper Seat37Tail16.upper)
        (ticketNorm ticket15 Donor15.upper Seat37Tail15.upper))).submatrix order id = matrixOf normalRows := by
  rw [Seat37Tail16.norm_rows, Seat37Tail15.norm_rows]
  ext i j
  have h := congrArg (fun n : Nat => (n : Q)) (checkOrder i j)
  simp only [Matrix.submatrix_apply, id_eq]
  rcases ho : order i with u | (u | u)
  · rw [Matrix.fromRows_apply_inl]
    change (rawNat (pure u).val j.val : Q) = (digit normalRows i.val j.val : Q)
    simpa only [orderNat,ho] using h
  · rw [Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inl]
    change (digit normalTicket16 u.val j.val : Q) = (digit normalRows i.val j.val : Q)
    simpa only [orderNat,ho] using h
  · rw [Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inr]
    change (digit normalTicket15 u.val j.val : Q) = (digit normalRows i.val j.val : Q)
    simpa only [orderNat,ho] using h

set_option maxHeartbeats 5000000 in
private theorem checkSeat : ∀ i j : Fin 29,
    matNat (fun (x : Fin 29) (y : Fin 71) => digit normalRows x.val y.val)
      (normNat Seat36.er Receiver.upper) i j = digit normalSeat i.val j.val := by decide +kernel

theorem assembledSeat :
    normalizedSeat sharedResidues Seat36.er pure
      (ticketNorm ticket16 Donor16.upper Seat37Tail16.upper)
      (ticketNorm ticket15 Donor15.upper Seat37Tail15.upper) order
      (matrixOf Receiver.upper) = matrixOf normalSeat := by
  unfold normalizedSeat
  rw [assembledRows]
  ext i j
  have h := congrArg (fun n : Nat => (n : Q)) (checkSeat i j)
  simpa only [matNat_cast, Matrix.mul_apply, matrixOf, normNat_cast] using h

#print axioms assembledRows
#print axioms assembledSeat
end RectangularH3.SmallWide.Split188.Seat37
