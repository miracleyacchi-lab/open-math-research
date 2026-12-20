import G29Small01Words0Receipt15Part0
import G29Small01Words0Receipt15Part1
import G29Small01Words0Receipt15Part2
import G29Small01Words0Receipt15Part3
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA15 : checkWordRange 960 32 = true :=
  checked_word_range_join 960 16 16 wordReceipt15Part0 wordReceipt15Part1
theorem wordSplitB15 : checkWordRange 992 32 = true :=
  checked_word_range_join 992 16 16 wordReceipt15Part2 wordReceipt15Part3
theorem wordReceipt15 : checkWordRange 960 64 = true :=
  checked_word_range_join 960 32 32 wordSplitA15 wordSplitB15
#print axioms wordReceipt15
end
end RectangularH3.External.G29.Small01.Bank0
