import G29Small01Words1Receipt0Part0
import G29Small01Words1Receipt0Part1
import G29Small01Words1Receipt0Part2
import G29Small01Words1Receipt0Part3
namespace RectangularH3.External.G29.Small01.Bank1
noncomputable section
private theorem wordHalfA : checkWordRange 0 32 = true :=
  checked_word_range_join 0 16 16 wordReceipt0Part0 wordReceipt0Part1
private theorem wordHalfB : checkWordRange 32 32 = true :=
  checked_word_range_join 32 16 16 wordReceipt0Part2 wordReceipt0Part3
theorem wordReceipt0 : checkWordRange 0 64=true :=
  checked_word_range_join 0 32 32 wordHalfA wordHalfB
#print axioms wordReceipt0
end
end RectangularH3.External.G29.Small01.Bank1
