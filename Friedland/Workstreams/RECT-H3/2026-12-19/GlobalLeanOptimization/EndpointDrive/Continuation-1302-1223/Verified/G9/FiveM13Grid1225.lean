import FiveM13Plan1225
import DualMaskedPadding1225
import M10W5D7Q13N15L3Witness1225
import M13W1D3Q3N8L3Witness1225
import M13W1D7Q3N15L0Witness1225
import M13W5D3Q13N8L1Witness1225

namespace RectangularH3.FiveM13Plan1225
open MaskedPeriod1140

theorem grid_5_26_31_1225 : GridSpan 5 26 31 68 :=
  grid_of_four_masks1225 M13W1D3Q3N8L31225.masked_witness M13W1D7Q3N15L01225.masked_witness
    M13W5D3Q13N8L11225.masked_witness
    (pad_canonical_dual1225 (k:=15) M10W5D7Q13N15L31225.masked_witness)

#print axioms grid_5_26_31_1225
end RectangularH3.FiveM13Plan1225
