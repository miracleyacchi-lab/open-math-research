import G29Block01BankSelection
namespace RectangularH3.External.G29
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem point607_bank0 : selectedPoint01 (609 : Fin 2208) = (113,114,[0]) := by
  decide +kernel

theorem point607_bank1 : selectedPoint01 (1710 : Fin 2208) = (275,276,[1]) := by
  decide +kernel

theorem ordinary607_bank0 : ordinaryPick01 0 607 = 609 := by decide
theorem ordinary607_bank1 : ordinaryPick01 1 607 = 1710 := by decide

#print axioms point607_bank0
#print axioms point607_bank1
end RectangularH3.External.G29
