import G29Small01Words0Receipt13Part0
import G29Small01Words0Receipt13Part1
import G29Small01Words0Receipt13Part2
import G29Small01Words0Receipt13Part3
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA13 : checkWordRange 832 32 = true :=
  checked_word_range_join 832 16 16 wordReceipt13Part0 wordReceipt13Part1
theorem wordSplitB13 : checkWordRange 864 32 = true :=
  checked_word_range_join 864 16 16 wordReceipt13Part2 wordReceipt13Part3
theorem wordReceipt13 : checkWordRange 832 64 = true :=
  checked_word_range_join 832 32 32 wordSplitA13 wordSplitB13
#print axioms wordReceipt13
end
end RectangularH3.External.G29.Small01.Bank0
