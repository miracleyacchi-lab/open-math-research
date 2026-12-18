import PairedCatalogBundleA16B78C139R0
import PairedCatalogBundleA16B78C139R1
import PairedCatalogBundleA16B78C139R2
import PairedCatalogBundleA16B78C139R3
import PairedCatalogBundleA16B78C139R4
import PairedCatalogBundleA16B78C139R5
import PairedCatalogBundleA16B78C139R6
import PairedCatalogBundleA16B78C139R7
import PairedCatalogBundleA16B78C139R8
import PairedCatalogBundleA16B78C139R9
import PairedCatalogBundleA16B78C139R10
import PairedCatalogBundleA16B78C139R11
import PairedCatalogBundleA16B78C139R12
import PairedCatalogBundleA16B78C139R13
import PairedCatalogBundleA16B78C139R14
import PairedCatalogBundleA16B78C139R15

namespace RectangularH3.SmallWide.Paired186.InputA16B78C139
open RectangularH3.EarlyTransport46 RectangularH3.SmallWide.Paired186

theorem pilot1678139_grid : GridSpan 16 78 139 (expected 16 78 139) := by
  change GridSpan 16 78 139 751
  refine catalog_grid_of_receivers (R:=roster) (next:=next)
    (W:=coreWidth) (T:=tailWidth) (P:=ink) ?_
  intro g
  fin_cases g
  · exact R0.pilot1678139_receiver0
  · exact R1.pilot1678139_receiver1
  · exact R2.pilot1678139_receiver2
  · exact R3.pilot1678139_receiver3
  · exact R4.pilot1678139_receiver4
  · exact R5.pilot1678139_receiver5
  · exact R6.pilot1678139_receiver6
  · exact R7.pilot1678139_receiver7
  · exact R8.pilot1678139_receiver8
  · exact R9.pilot1678139_receiver9
  · exact R10.pilot1678139_receiver10
  · exact R11.pilot1678139_receiver11
  · exact R12.pilot1678139_receiver12
  · exact R13.pilot1678139_receiver13
  · exact R14.pilot1678139_receiver14
  · exact R15.pilot1678139_receiver15

#print axioms pilot1678139_grid
end RectangularH3.SmallWide.Paired186.InputA16B78C139
