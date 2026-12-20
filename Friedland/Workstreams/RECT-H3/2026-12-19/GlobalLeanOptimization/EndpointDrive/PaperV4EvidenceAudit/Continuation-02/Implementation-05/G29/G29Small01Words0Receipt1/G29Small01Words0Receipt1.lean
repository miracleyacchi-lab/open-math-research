import G29Small01Words0Receipt1Part0
import G29Small01Words0Receipt1Part1
import G29Small01Words0Receipt1Part2
import G29Small01Words0Receipt1Part3
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA1 : checkWordRange 64 32 = true :=
  checked_word_range_join 64 16 16 wordReceipt1Part0 wordReceipt1Part1
theorem wordSplitB1 : checkWordRange 96 32 = true :=
  checked_word_range_join 96 16 16 wordReceipt1Part2 wordReceipt1Part3
theorem wordReceipt1 : checkWordRange 64 64 = true :=
  checked_word_range_join 64 32 32 wordSplitA1 wordSplitB1
#print axioms wordReceipt1
end
end RectangularH3.External.G29.Small01.Bank0
