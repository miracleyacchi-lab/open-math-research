import G29OneTargetAllocationData
namespace RectangularH3.G29OneTarget
set_option maxRecDepth 8000
theorem checked_4 :
    (List.range' 20 5).all donorOK = true ∧
    (List.range' 20 5).all receiverOK = true := by
  decide +kernel
#print axioms checked_4
end RectangularH3.G29OneTarget
