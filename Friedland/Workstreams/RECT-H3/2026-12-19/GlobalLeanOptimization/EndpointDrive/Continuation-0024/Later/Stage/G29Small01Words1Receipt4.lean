import G29Small01Words1Receipt4Part0
import G29Small01Words1Receipt4Part1
import G29Small01Words1Receipt4Part2
import G29Small01Words1Receipt4Part3
namespace RectangularH3.External.G29.Small01.Bank1
noncomputable section
private theorem wordHalfA : checkWordRange 256 32 = true :=
  checked_word_range_join 256 16 16 wordReceipt4Part0 wordReceipt4Part1
private theorem wordHalfB : checkWordRange 288 32 = true :=
  checked_word_range_join 288 16 16 wordReceipt4Part2 wordReceipt4Part3
theorem wordReceipt4 : checkWordRange 256 64=true :=
  checked_word_range_join 256 32 32 wordHalfA wordHalfB
#print axioms wordReceipt4
end
end RectangularH3.External.G29.Small01.Bank1
