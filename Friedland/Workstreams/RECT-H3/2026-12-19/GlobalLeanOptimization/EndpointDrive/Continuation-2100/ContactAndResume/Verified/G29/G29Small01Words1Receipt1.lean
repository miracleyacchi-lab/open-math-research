import G29Small01Words1Receipt1Part0
import G29Small01Words1Receipt1Part1
import G29Small01Words1Receipt1Part2
import G29Small01Words1Receipt1Part3
namespace RectangularH3.External.G29.Small01.Bank1
noncomputable section
private theorem wordHalfA : checkWordRange 64 32 = true :=
  checked_word_range_join 64 16 16 wordReceipt1Part0 wordReceipt1Part1
private theorem wordHalfB : checkWordRange 96 32 = true :=
  checked_word_range_join 96 16 16 wordReceipt1Part2 wordReceipt1Part3
theorem wordReceipt1 : checkWordRange 64 64=true :=
  checked_word_range_join 64 32 32 wordHalfA wordHalfB
#print axioms wordReceipt1
end
end RectangularH3.External.G29.Small01.Bank1
