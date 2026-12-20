import G29Small01Words0Receipt9Part0
import G29Small01Words0Receipt9Part1
import G29Small01Words0Receipt9Part2
import G29Small01Words0Receipt9Part3
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA9 : checkWordRange 576 32 = true :=
  checked_word_range_join 576 16 16 wordReceipt9Part0 wordReceipt9Part1
theorem wordSplitB9 : checkWordRange 608 32 = true :=
  checked_word_range_join 608 16 16 wordReceipt9Part2 wordReceipt9Part3
theorem wordReceipt9 : checkWordRange 576 64 = true :=
  checked_word_range_join 576 32 32 wordSplitA9 wordSplitB9
#print axioms wordReceipt9
end
end RectangularH3.External.G29.Small01.Bank0
