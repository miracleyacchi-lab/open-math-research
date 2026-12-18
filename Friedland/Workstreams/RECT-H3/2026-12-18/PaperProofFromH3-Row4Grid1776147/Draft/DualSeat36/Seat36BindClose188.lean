import Seat36BindSeat188
import Mathlib.Tactic.NormNum.Prime
import Seat36BindDonor15188
import Seat36BindDonor16188
import Seat36BindTail15188
import Seat36BindTail16188
import Seat36RawSuccessor15188
import Seat36RawSuccessor16188

namespace RectangularH3.SmallWide.Split188
open Matrix RectangularH3.SmallWide.Split186
noncomputable section
local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

theorem seat36_residue_det_ne_zero :
    (twoTicketSeat Raw.sharedResidues Seat36.receiver Seat36.er Seat36.pure
      (Seat36.ticket16.eval Raw.sharedResidues) (Seat36.ticket15.eval Raw.sharedResidues)
      Seat36.order).det ≠ 0 := by
  let Y := Raw.sharedResidues
  let C := Seat36.ticket16
  let D := Seat36.ticket15
  obtain ⟨α, hα, ha⟩ := ticketRows_normalized Y C.owner C.succ C.es C.ed C.et C.earlier C.core
    (matrixOf Successor16.upper) (matrixOf Donor16.upper) (matrixOf Tail16.upper)
    RawSuccessor16.normal_def RawSuccessor16.nonzero_pivot BindDonor16.normal_def
    BindDonor16.nonzero_pivot BindTail16.normal_def BindTail16.nonzero_pivot
  obtain ⟨β, hβ, hb⟩ := ticketRows_normalized Y D.owner D.succ D.es D.ed D.et D.earlier D.core
    (matrixOf Successor15.upper) (matrixOf Donor15.upper) (matrixOf Tail15.upper)
    RawSuccessor15.normal_def RawSuccessor15.nonzero_pivot BindDonor15.normal_def
    BindDonor15.nonzero_pivot BindTail15.normal_def BindTail15.nonzero_pivot
  apply twoTicketSeat_det_ne_of_normalized Y Seat36.receiver Seat36.er Seat36.pure
    (C.eval Y) (ticketNorm C Donor16.upper Tail16.upper)
    (D.eval Y) (ticketNorm D Donor15.upper Tail15.upper) Seat36.order
    (matrixOf Receiver.upper) RawReceiver.normal_def RawReceiver.nonzero_pivot
    α β hα hβ ha hb (matrixOf Scaling.norm) Scaling.normalized_det_ne_zero (fun _ => 1)
  intro i j
  rw [one_mul, seat_read]

theorem seat36_shared_surjective {F : Type*} [Field F] [CharZero F] :
    Function.Surjective
      (twoTicketSeat (Raw.sharedY.map (Int.castRingHom F)) Seat36.receiver Seat36.er Seat36.pure
        (Seat36.ticket16.eval (Raw.sharedY.map (Int.castRingHom F)))
        (Seat36.ticket15.eval (Raw.sharedY.map (Int.castRingHom F))) Seat36.order).mulVec := by
  apply twoTicketShared_ZMod_surj (p := 65521)
  rw [Raw.shared_reduction]
  exact seat36_residue_det_ne_zero

#print axioms seat36_residue_det_ne_zero
#print axioms seat36_shared_surjective
end
end RectangularH3.SmallWide.Split188
