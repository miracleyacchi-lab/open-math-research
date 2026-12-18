import PairedCatalogBundleA16B81C145R0
import PairedCatalogBundleA16B81C145R1
import PairedCatalogBundleA16B81C145R2
import PairedCatalogBundleA16B81C145R3
import PairedCatalogBundleA16B81C145R4
import PairedCatalogBundleA16B81C145R5
import PairedCatalogBundleA16B81C145R6
import PairedCatalogBundleA16B81C145R7
import PairedCatalogBundleA16B81C145R8
import PairedCatalogBundleA16B81C145R9
import PairedCatalogBundleA16B81C145R10
import PairedCatalogBundleA16B81C145R11
import PairedCatalogBundleA16B81C145R12
import PairedCatalogBundleA16B81C145R13
import PairedCatalogBundleA16B81C145R14
import PairedCatalogBundleA16B81C145R15

namespace RectangularH3.SmallWide.Paired186.InputA16B81C145
open RectangularH3.EarlyTransport46 RectangularH3.SmallWide.Paired186

theorem pilot1681145_grid : GridSpan 16 81 145 (expected 16 81 145) := by
  change GridSpan 16 81 145 783
  refine catalog_grid_of_receivers (R:=roster) (next:=next)
    (W:=coreWidth) (T:=tailWidth) (P:=ink) ?_
  intro g
  fin_cases g
  · exact R0.pilot1681145_receiver0
  · exact R1.pilot1681145_receiver1
  · exact R2.pilot1681145_receiver2
  · exact R3.pilot1681145_receiver3
  · exact R4.pilot1681145_receiver4
  · exact R5.pilot1681145_receiver5
  · exact R6.pilot1681145_receiver6
  · exact R7.pilot1681145_receiver7
  · exact R8.pilot1681145_receiver8
  · exact R9.pilot1681145_receiver9
  · exact R10.pilot1681145_receiver10
  · exact R11.pilot1681145_receiver11
  · exact R12.pilot1681145_receiver12
  · exact R13.pilot1681145_receiver13
  · exact R14.pilot1681145_receiver14
  · exact R15.pilot1681145_receiver15

#print axioms pilot1681145_grid
end RectangularH3.SmallWide.Paired186.InputA16B81C145
