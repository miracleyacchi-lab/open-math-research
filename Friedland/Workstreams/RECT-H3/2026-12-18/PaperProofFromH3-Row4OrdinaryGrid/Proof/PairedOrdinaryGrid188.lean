import PairedOrdinaryClose0187
import PairedOrdinaryClose1188
import PairedOrdinaryClose2188
import PairedOrdinaryClose3188
import PairedOrdinaryClose4188
import PairedOrdinaryClose5188
import PairedOrdinaryClose6188
import PairedOrdinaryClose7188
import PairedOrdinaryClose8188
import PairedOrdinaryClose9188
import PairedOrdinaryClose10188
import PairedOrdinaryClose11188
import PairedOrdinaryClose12188
import PairedOrdinaryClose13188
import PairedOrdinaryClose14188
import PairedOrdinaryClose15188


namespace RectangularH3.SmallWide.Paired186.Ordinary
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Paired187.Ordinary

theorem ordinary_format_grid : GridSpan 16 71 131 689 := by
  refine grid_of_paired_receipt_certificates (b:=71) (c:=131) roster next addr0 ?_
  intro g
  fin_cases g
  · exact ordinary_receiver0
  · exact ordinary_receiver1
  · exact ordinary_receiver2
  · exact ordinary_receiver3
  · exact ordinary_receiver4
  · exact ordinary_receiver5
  · exact ordinary_receiver6
  · exact ordinary_receiver7
  · exact ordinary_receiver8
  · exact ordinary_receiver9
  · exact ordinary_receiver10
  · exact ordinary_receiver11
  · exact ordinary_receiver12
  · exact ordinary_receiver13
  · exact ordinary_receiver14
  · exact ordinary_receiver15

/-- The complete second paired format at the official critical rank. -/
theorem ordinary_format_grid_expected : GridSpan 16 71 131 (expected 16 71 131) := by
  change GridSpan 16 71 131 689
  exact ordinary_format_grid

#print axioms ordinary_format_grid_expected
end RectangularH3.SmallWide.Paired186.Ordinary
