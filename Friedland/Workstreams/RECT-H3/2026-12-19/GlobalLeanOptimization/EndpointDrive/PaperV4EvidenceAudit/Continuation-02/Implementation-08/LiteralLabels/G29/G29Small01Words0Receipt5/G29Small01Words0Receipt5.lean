import G29Small01Words0Receipt5Part0
import G29Small01Words0Receipt5Part1
import G29Small01Words0Receipt5Part2
import G29Small01Words0Receipt5Part3
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA5 : checkWordRange 320 32 = true :=
  checked_word_range_join 320 16 16 wordReceipt5Part0 wordReceipt5Part1
theorem wordSplitB5 : checkWordRange 352 32 = true :=
  checked_word_range_join 352 16 16 wordReceipt5Part2 wordReceipt5Part3
theorem wordReceipt5 : checkWordRange 320 64 = true :=
  checked_word_range_join 320 32 32 wordSplitA5 wordSplitB5
#print axioms wordReceipt5
end
end RectangularH3.External.G29.Small01.Bank0
