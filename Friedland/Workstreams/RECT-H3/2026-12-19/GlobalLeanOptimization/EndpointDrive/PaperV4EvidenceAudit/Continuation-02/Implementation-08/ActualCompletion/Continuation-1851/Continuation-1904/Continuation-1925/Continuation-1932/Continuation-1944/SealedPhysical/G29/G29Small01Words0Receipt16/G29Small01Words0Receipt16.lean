import G29Small01Words0RangeJoin
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA16 : checkWordRange 1024 17 = true :=
  (checkPortable_eq _ _).symm.trans (by decide +kernel)

theorem wordReceipt16 : checkWordRange 1024 17 = true :=
  wordSplitA16
#print axioms wordReceipt16
end
end RectangularH3.External.G29.Small01.Bank0
