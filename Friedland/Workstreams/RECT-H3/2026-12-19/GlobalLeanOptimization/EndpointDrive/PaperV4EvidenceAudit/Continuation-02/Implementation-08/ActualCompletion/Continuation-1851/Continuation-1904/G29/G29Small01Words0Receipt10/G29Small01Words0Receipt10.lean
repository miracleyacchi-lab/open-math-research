import G29Small01Words0RangeJoin
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA10 : checkWordRange 640 32 = true :=
  (checkPortable_eq _ _).symm.trans (by decide +kernel)
theorem wordSplitB10 : checkWordRange 672 32 = true :=
  (checkPortable_eq _ _).symm.trans (by decide +kernel)

theorem wordReceipt10 : checkWordRange 640 64 = true :=
  checked_word_range_join 640 32 32 wordSplitA10 wordSplitB10
#print axioms wordReceipt10
end
end RectangularH3.External.G29.Small01.Bank0
