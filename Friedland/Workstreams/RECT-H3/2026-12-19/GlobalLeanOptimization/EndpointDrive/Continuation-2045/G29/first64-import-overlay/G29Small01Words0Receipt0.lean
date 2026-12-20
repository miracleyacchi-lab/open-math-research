import G29Small01Words0Import0Part0
import G29Small01Words0Import0Part1
import G29Small01Words0Import0Part2
import G29Small01Words0Import0Part3
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
private theorem importHalfA : checkWordRange 0 32 = true :=
  checked_word_range_join 0 16 16 wordImport0Part0 wordImport0Part1
private theorem importHalfB : checkWordRange 32 32 = true :=
  checked_word_range_join 32 16 16 wordImport0Part2 wordImport0Part3
theorem wordReceipt0 : checkWordRange 0 64=true :=
  checked_word_range_join 0 32 32 importHalfA importHalfB
#print axioms wordReceipt0
end
end RectangularH3.External.G29.Small01.Bank0
