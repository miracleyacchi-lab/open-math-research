import G29Small01Words0Receipt3Part0
import G29Small01Words0Receipt3Part1
import G29Small01Words0Receipt3Part2
import G29Small01Words0Receipt3Part3
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA3 : checkWordRange 192 32 = true :=
  checked_word_range_join 192 16 16 wordReceipt3Part0 wordReceipt3Part1
theorem wordSplitB3 : checkWordRange 224 32 = true :=
  checked_word_range_join 224 16 16 wordReceipt3Part2 wordReceipt3Part3
theorem wordReceipt3 : checkWordRange 192 64 = true :=
  checked_word_range_join 192 32 32 wordSplitA3 wordSplitB3
#print axioms wordReceipt3
end
end RectangularH3.External.G29.Small01.Bank0
