import G29Small01Words0Receipt12Part0
import G29Small01Words0Receipt12Part1
import G29Small01Words0Receipt12Part2
import G29Small01Words0Receipt12Part3
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA12 : checkWordRange 768 32 = true :=
  checked_word_range_join 768 16 16 wordReceipt12Part0 wordReceipt12Part1
theorem wordSplitB12 : checkWordRange 800 32 = true :=
  checked_word_range_join 800 16 16 wordReceipt12Part2 wordReceipt12Part3
theorem wordReceipt12 : checkWordRange 768 64 = true :=
  checked_word_range_join 768 32 32 wordSplitA12 wordSplitB12
#print axioms wordReceipt12
end
end RectangularH3.External.G29.Small01.Bank0
