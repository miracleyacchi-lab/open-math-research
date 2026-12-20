import G29Small01Words0Exec
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordReceipt0 : checkWordRange 0 64=true := 
  (checkPortable_eq _ _).symm.trans (by decide +kernel)
end
end RectangularH3.External.G29.Small01.Bank0
