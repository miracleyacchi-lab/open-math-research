import PairedCatalogPilotReceiver190
import PairedCatalogInputA17B76C147ReceiverR1
import PairedCatalogInputA17B76C147ReceiverR2
import PairedCatalogInputA17B76C147ReceiverR3
import PairedCatalogInputA17B76C147ReceiverR4
import PairedCatalogInputA17B76C147ReceiverR5
import PairedCatalogInputA17B76C147ReceiverR6
import PairedCatalogInputA17B76C147ReceiverR7
import PairedCatalogInputA17B76C147ReceiverR8
import PairedCatalogInputA17B76C147ReceiverR9
import PairedCatalogInputA17B76C147ReceiverR10
import PairedCatalogInputA17B76C147ReceiverR11
import PairedCatalogInputA17B76C147ReceiverR12
import PairedCatalogInputA17B76C147ReceiverR13
import PairedCatalogInputA17B76C147ReceiverR14
import PairedCatalogInputA17B76C147ReceiverR15
import PairedCatalogInputA17B76C147ReceiverR16

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147
open RectangularH3.EarlyTransport46 RectangularH3.SmallWide.Paired186

/-- Complete grid application. All 17 receiver arguments must be
independently proved before this module can be relied on. -/
theorem pilot1776147_grid : GridSpan 17 76 147 (expected 17 76 147) := by
  change GridSpan 17 76 147 798
  refine catalog_grid_of_receivers (R:=roster) (next:=next)
    (W:=coreWidth) (T:=tailWidth) (P:=ink) ?_
  intro g
  fin_cases g
  · exact R0.pilot1776147_receiver0
  · exact R1.pilot1776147_receiver1
  · exact R2.pilot1776147_receiver2
  · exact R3.pilot1776147_receiver3
  · exact R4.pilot1776147_receiver4
  · exact R5.pilot1776147_receiver5
  · exact R6.pilot1776147_receiver6
  · exact R7.pilot1776147_receiver7
  · exact R8.pilot1776147_receiver8
  · exact R9.pilot1776147_receiver9
  · exact R10.pilot1776147_receiver10
  · exact R11.pilot1776147_receiver11
  · exact R12.pilot1776147_receiver12
  · exact R13.pilot1776147_receiver13
  · exact R14.pilot1776147_receiver14
  · exact R15.pilot1776147_receiver15
  · exact R16.pilot1776147_receiver16

#print axioms pilot1776147_grid
end RectangularH3.SmallWide.Paired186.InputA17B76C147
