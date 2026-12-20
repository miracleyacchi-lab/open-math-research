import G29Small01Words0RangeJoin
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordReceipt7Part1 : checkWordRange 464 16 = true :=
  (checkPortable_eq 464 16).symm.trans (by decide +kernel)
#print axioms wordReceipt7Part1
end
end RectangularH3.External.G29.Small01.Bank0
