import Seat36BindRows188
import Seat36RawReceiver188
import Seat36Scaling188

namespace RectangularH3.SmallWide.Split188
open Matrix RectangularH3.SmallWide.Split186

set_option maxHeartbeats 5000000 in
private theorem checkSeat : ∀ i j : Fin 29,
    matNat (fun (x : Fin 29) (y : Fin 71) => digit digitsRows x.val y.val)
      (normNat Seat36.er Receiver.upper) i j = digit Scaling.norm i.val j.val := by
  decide +kernel

theorem seat_read : normalizedSeat Raw.sharedResidues Seat36.er Seat36.pure
    (ticketNorm Seat36.ticket16 Donor16.upper Tail16.upper)
    (ticketNorm Seat36.ticket15 Donor15.upper Tail15.upper)
    Seat36.order (matrixOf Receiver.upper) = matrixOf Scaling.norm := by
  unfold normalizedSeat
  rw [seat_rows_read]
  ext i j
  have h := congrArg (fun a : Nat => (a : Q)) (checkSeat i j)
  simpa only [matNat_cast, Matrix.mul_apply, matrixOf, normNat_cast] using h

#print axioms seat_read
end RectangularH3.SmallWide.Split188
