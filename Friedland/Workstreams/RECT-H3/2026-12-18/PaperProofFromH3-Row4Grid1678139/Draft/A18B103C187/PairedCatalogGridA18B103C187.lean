import PairedCatalogBundleA18B103C187R0
import PairedCatalogBundleA18B103C187R1
import PairedCatalogBundleA18B103C187R2
import PairedCatalogBundleA18B103C187R3
import PairedCatalogBundleA18B103C187R4
import PairedCatalogBundleA18B103C187R5
import PairedCatalogBundleA18B103C187R6
import PairedCatalogBundleA18B103C187R7
import PairedCatalogBundleA18B103C187R8
import PairedCatalogBundleA18B103C187R9
import PairedCatalogBundleA18B103C187R10
import PairedCatalogBundleA18B103C187R11
import PairedCatalogBundleA18B103C187R12
import PairedCatalogBundleA18B103C187R13
import PairedCatalogBundleA18B103C187R14
import PairedCatalogBundleA18B103C187R15
import PairedCatalogBundleA18B103C187R16
import PairedCatalogBundleA18B103C187R17

namespace RectangularH3.SmallWide.Paired186.InputA18B103C187
open RectangularH3.EarlyTransport46 RectangularH3.SmallWide.Paired186

theorem pilot18103187_grid : GridSpan 18 103 187 (expected 18 103 187) := by
  change GridSpan 18 103 187 1133
  refine catalog_grid_of_receivers (R:=roster) (next:=next)
    (W:=coreWidth) (T:=tailWidth) (P:=ink) ?_
  intro g
  fin_cases g
  · exact R0.pilot18103187_receiver0
  · exact R1.pilot18103187_receiver1
  · exact R2.pilot18103187_receiver2
  · exact R3.pilot18103187_receiver3
  · exact R4.pilot18103187_receiver4
  · exact R5.pilot18103187_receiver5
  · exact R6.pilot18103187_receiver6
  · exact R7.pilot18103187_receiver7
  · exact R8.pilot18103187_receiver8
  · exact R9.pilot18103187_receiver9
  · exact R10.pilot18103187_receiver10
  · exact R11.pilot18103187_receiver11
  · exact R12.pilot18103187_receiver12
  · exact R13.pilot18103187_receiver13
  · exact R14.pilot18103187_receiver14
  · exact R15.pilot18103187_receiver15
  · exact R16.pilot18103187_receiver16
  · exact R17.pilot18103187_receiver17

#print axioms pilot18103187_grid
end RectangularH3.SmallWide.Paired186.InputA18B103C187
