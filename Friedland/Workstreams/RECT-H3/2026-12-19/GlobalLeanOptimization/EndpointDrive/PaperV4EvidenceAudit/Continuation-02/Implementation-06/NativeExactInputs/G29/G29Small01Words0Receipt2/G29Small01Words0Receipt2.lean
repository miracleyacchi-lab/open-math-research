import G29Small01Words0Receipt2Part0
import G29Small01Words0Receipt2Part1
import G29Small01Words0Receipt2Part2
import G29Small01Words0Receipt2Part3
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA2 : checkWordRange 128 32 = true :=
  checked_word_range_join 128 16 16 wordReceipt2Part0 wordReceipt2Part1
theorem wordSplitB2 : checkWordRange 160 32 = true :=
  checked_word_range_join 160 16 16 wordReceipt2Part2 wordReceipt2Part3
theorem wordReceipt2 : checkWordRange 128 64 = true :=
  checked_word_range_join 128 32 32 wordSplitA2 wordSplitB2
#print axioms wordReceipt2
end
end RectangularH3.External.G29.Small01.Bank0
