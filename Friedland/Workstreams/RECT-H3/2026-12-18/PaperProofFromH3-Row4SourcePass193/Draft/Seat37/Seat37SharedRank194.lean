import Seat37AssembledRead194
import Seat36BindDonor15188
import Seat36BindDonor16188
import Seat36RawReceiver188
import Seat36RawSuccessor15188
import Seat36RawSuccessor16188
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.SmallWide.Split188.Seat37
open Matrix RectangularH3.SmallWide.Split186 RectangularH3.SmallWide.RepChart153
noncomputable section
local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

theorem residue_rank :
    (twoTicketSeat sharedResidues Seat36.receiver Seat36.er pure
      (ticket16.eval sharedResidues) (ticket15.eval sharedResidues) order).det ≠ 0 := by
  obtain ⟨x,hx,h16⟩ := ticketRows_normalized Raw.sharedResidues
    ticket16.owner ticket16.succ ticket16.es ticket16.ed ticket16.et ticket16.earlier ticket16.core
    (matrixOf Successor16.upper) (matrixOf Donor16.upper) (matrixOf Seat37Tail16.upper)
    RawSuccessor16.normal_def RawSuccessor16.nonzero_pivot BindDonor16.normal_def
    BindDonor16.nonzero_pivot Seat37Tail16.actual_norm Seat37Tail16.actual_det
  obtain ⟨y,hy,h15⟩ := ticketRows_normalized Raw.sharedResidues
    ticket15.owner ticket15.succ ticket15.es ticket15.ed ticket15.et ticket15.earlier ticket15.core
    (matrixOf Successor15.upper) (matrixOf Donor15.upper) (matrixOf Seat37Tail15.upper)
    RawSuccessor15.normal_def RawSuccessor15.nonzero_pivot BindDonor15.normal_def
    BindDonor15.nonzero_pivot Seat37Tail15.actual_norm Seat37Tail15.actual_det
  have hr : pivotLeft (sharedResidues.submatrix Seat36.receiver id) Seat36.er * matrixOf Receiver.upper =
      -pivotRight (sharedResidues.submatrix Seat36.receiver id) Seat36.er := by
    rw [receiver_unchanged]
    exact RawReceiver.normal_def
  have hd : (pivotLeft (sharedResidues.submatrix Seat36.receiver id) Seat36.er).det ≠ 0 := by
    rw [receiver_unchanged]
    exact RawReceiver.nonzero_pivot
  have h16' : ticket16.eval sharedResidues = x • ticketNorm ticket16 Donor16.upper Seat37Tail16.upper :=
    eval16_unchanged.trans h16
  have h15' : ticket15.eval sharedResidues = y • ticketNorm ticket15 Donor15.upper Seat37Tail15.upper :=
    eval15_unchanged.trans h15
  apply twoTicketSeat_det_ne_of_normalized sharedResidues Seat36.receiver Seat36.er pure
    (ticket16.eval sharedResidues) (ticketNorm ticket16 Donor16.upper Seat37Tail16.upper)
    (ticket15.eval sharedResidues) (ticketNorm ticket15 Donor15.upper Seat37Tail15.upper)
    order (matrixOf Receiver.upper) hr hd x y hx hy h16' h15'
    (matrixOf normalSeat) normalized_seat_nonzero (fun _ => 1)
  intro i j
  rw [one_mul, assembledSeat]

theorem shared_rank {F : Type*} [Field F] [CharZero F] :
    Function.Surjective
      (twoTicketSeat (sharedY.map (Int.castRingHom F)) Seat36.receiver Seat36.er pure
        (ticket16.eval (sharedY.map (Int.castRingHom F)))
        (ticket15.eval (sharedY.map (Int.castRingHom F))) order).mulVec := by
  apply twoTicketShared_ZMod_surj (p := 65521)
  rw [reduction]
  exact residue_rank

#print axioms residue_rank
#print axioms shared_rank
end
end RectangularH3.SmallWide.Split188.Seat37
