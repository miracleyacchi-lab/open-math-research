import PairedCatalogInputA24B82C201TagsR1

namespace RectangularH3.SmallWide.Paired186.InputA24B82C201.R1
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot2482201_receiver1 :
    Nonempty (PairedReceiptCertificate (b:=82) (c:=201) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (1 : Fin 24)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR1 tagAgreeR1 maskR1 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot2482201_receiver1
end RectangularH3.SmallWide.Paired186.InputA24B82C201.R1
