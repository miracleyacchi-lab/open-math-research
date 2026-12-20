import G29Small01Words0Receipt6Part0
import G29Small01Words0Receipt6Part1
import G29Small01Words0Receipt6Part2
import G29Small01Words0Receipt6Part3
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA6 : checkWordRange 384 32 = true :=
  checked_word_range_join 384 16 16 wordReceipt6Part0 wordReceipt6Part1
theorem wordSplitB6 : checkWordRange 416 32 = true :=
  checked_word_range_join 416 16 16 wordReceipt6Part2 wordReceipt6Part3
theorem wordReceipt6 : checkWordRange 384 64 = true :=
  checked_word_range_join 384 32 32 wordSplitA6 wordSplitB6
#print axioms wordReceipt6
end
end RectangularH3.External.G29.Small01.Bank0
