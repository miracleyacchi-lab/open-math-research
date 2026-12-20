import G29Small01Words0Receipt4Part0
import G29Small01Words0Receipt4Part1
import G29Small01Words0Receipt4Part2
import G29Small01Words0Receipt4Part3
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA4 : checkWordRange 256 32 = true :=
  checked_word_range_join 256 16 16 wordReceipt4Part0 wordReceipt4Part1
theorem wordSplitB4 : checkWordRange 288 32 = true :=
  checked_word_range_join 288 16 16 wordReceipt4Part2 wordReceipt4Part3
theorem wordReceipt4 : checkWordRange 256 64 = true :=
  checked_word_range_join 256 32 32 wordSplitA4 wordSplitB4
#print axioms wordReceipt4
end
end RectangularH3.External.G29.Small01.Bank0
