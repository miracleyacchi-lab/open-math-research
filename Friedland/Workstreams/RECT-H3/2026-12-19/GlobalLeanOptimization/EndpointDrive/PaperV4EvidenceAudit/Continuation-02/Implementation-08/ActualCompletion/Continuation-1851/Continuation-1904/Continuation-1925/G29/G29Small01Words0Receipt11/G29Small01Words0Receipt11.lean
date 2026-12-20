import G29Small01Words0Receipt11Part0
import G29Small01Words0Receipt11Part1
import G29Small01Words0Receipt11Part2
import G29Small01Words0Receipt11Part3
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA11 : checkWordRange 704 32 = true :=
  checked_word_range_join 704 16 16 wordReceipt11Part0 wordReceipt11Part1
theorem wordSplitB11 : checkWordRange 736 32 = true :=
  checked_word_range_join 736 16 16 wordReceipt11Part2 wordReceipt11Part3
theorem wordReceipt11 : checkWordRange 704 64 = true :=
  checked_word_range_join 704 32 32 wordSplitA11 wordSplitB11
#print axioms wordReceipt11
end
end RectangularH3.External.G29.Small01.Bank0
