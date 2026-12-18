import Seat36NatExpr188
import Seat36ChartDonor15188
import Seat36ChartTail15188

namespace RectangularH3.SmallWide.Split188.BindTicket15
open Matrix

def digitsTicket : Digits := #[
  #[7886,6488,62710,14668,57015,47824,10561,16300,54170,720,24652,61140,45983,11070,6445,30844,59697,58823,56825,41488,49476,64559,56808,38979,19649,44190,10338,18115,54071,56179,35112,54342,63742,50906,1066,16408,9253,47329,18166,31392,64633,48445,52656,38573,10129,13758,20493,63614,40758,49898,16409,32445,48818,51575,3595,20190,37051,35957,64815,30250,44533,6688,37040,26783,63627,7432,8687,18437,54537,19407,41488]
]

set_option maxHeartbeats 5000000 in
private theorem checkTicket : ∀ i : Fin 1, ∀ j : Fin 71,
    ticketNat Seat36.ticket15 Donor15.upper Tail15.upper i j = digit digitsTicket i.val j.val := by
  decide +kernel

theorem ticket_read : ticketNorm Seat36.ticket15 Donor15.upper Tail15.upper = matrixOf digitsTicket := by
  ext i j
  exact (ticketNat_cast _ _ _ _ _).symm.trans (congrArg (fun a : Nat => (a : Q)) (checkTicket i j))

#print axioms ticket_read
end RectangularH3.SmallWide.Split188.BindTicket15
