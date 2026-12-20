import G29Small01Words1RangeJoin
namespace RectangularH3.External.G29.Small01.Bank1
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordReceipt4Part0 : checkWordRange 256 16 = true :=
  (checkPortable_eq 256 16).symm.trans (by decide +kernel)
#print axioms wordReceipt4Part0
end
end RectangularH3.External.G29.Small01.Bank1
