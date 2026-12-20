import G29Small01Words1Receipt3Part0
import G29Small01Words1Receipt3Part1
import G29Small01Words1Receipt3Part2
import G29Small01Words1Receipt3Part3
namespace RectangularH3.External.G29.Small01.Bank1
noncomputable section
private theorem wordHalfA : checkWordRange 192 32 = true :=
  checked_word_range_join 192 16 16 wordReceipt3Part0 wordReceipt3Part1
private theorem wordHalfB : checkWordRange 224 32 = true :=
  checked_word_range_join 224 16 16 wordReceipt3Part2 wordReceipt3Part3
theorem wordReceipt3 : checkWordRange 192 64=true :=
  checked_word_range_join 192 32 32 wordHalfA wordHalfB
#print axioms wordReceipt3
end
end RectangularH3.External.G29.Small01.Bank1
