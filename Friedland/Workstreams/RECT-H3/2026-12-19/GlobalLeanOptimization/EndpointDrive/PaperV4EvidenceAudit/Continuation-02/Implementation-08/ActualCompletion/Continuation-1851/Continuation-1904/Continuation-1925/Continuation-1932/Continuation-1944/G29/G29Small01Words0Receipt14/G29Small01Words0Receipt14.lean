import G29Small01Words0RangeJoin
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordSplitA14 : checkWordRange 896 32 = true :=
  (checkPortable_eq _ _).symm.trans (by decide +kernel)
theorem wordSplitB14 : checkWordRange 928 32 = true :=
  (checkPortable_eq _ _).symm.trans (by decide +kernel)

theorem wordReceipt14 : checkWordRange 896 64 = true :=
  checked_word_range_join 896 32 32 wordSplitA14 wordSplitB14
#print axioms wordReceipt14
end
end RectangularH3.External.G29.Small01.Bank0
