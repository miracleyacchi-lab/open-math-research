import PairedOrdinaryRaw187
import PairedOrdinaryMiddle0187
import PairedBankRaw187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

set_option maxHeartbeats 1500000 in
theorem rawBank0_binding (i : Fin 12) :
    ∀ u : BankIndex (bank0 i), rawMiddle0 (bankSlots0 i) (bank0Order i u) =
      bankRawLabel (bank0OK i) u := by
  fin_cases i <;> decide +kernel

#print axioms rawBank0_binding
end
end RectangularH3.SmallWide.Paired186.Ordinary
