import G29Small01Words0Receipt8Part0
import G29Small01Words0Receipt8Part1
import G29Small01Words0Receipt8Part2
import G29Small01Words0Receipt8Part3
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA8 : checkWordRange 512 32 = true :=
  checked_word_range_join 512 16 16 wordReceipt8Part0 wordReceipt8Part1
theorem wordSplitB8 : checkWordRange 544 32 = true :=
  checked_word_range_join 544 16 16 wordReceipt8Part2 wordReceipt8Part3
theorem wordReceipt8 : checkWordRange 512 64 = true :=
  checked_word_range_join 512 32 32 wordSplitA8 wordSplitB8
#print axioms wordReceipt8
end
end RectangularH3.External.G29.Small01.Bank0
