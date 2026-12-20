import G29Small01Words1Receipt2Part0
import G29Small01Words1Receipt2Part1
import G29Small01Words1Receipt2Part2
import G29Small01Words1Receipt2Part3
namespace RectangularH3.External.G29.Small01.Bank1
noncomputable section
private theorem wordHalfA : checkWordRange 128 32 = true :=
  checked_word_range_join 128 16 16 wordReceipt2Part0 wordReceipt2Part1
private theorem wordHalfB : checkWordRange 160 32 = true :=
  checked_word_range_join 160 16 16 wordReceipt2Part2 wordReceipt2Part3
theorem wordReceipt2 : checkWordRange 128 64=true :=
  checked_word_range_join 128 32 32 wordHalfA wordHalfB
#print axioms wordReceipt2
end
end RectangularH3.External.G29.Small01.Bank1
