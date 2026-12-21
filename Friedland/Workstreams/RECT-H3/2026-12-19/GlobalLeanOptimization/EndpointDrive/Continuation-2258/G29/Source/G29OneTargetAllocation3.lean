import G29OneTargetAllocationData
namespace RectangularH3.G29OneTarget
set_option maxRecDepth 8000
theorem checked_3 :
    (List.range' 15 5).all donorOK = true ∧
    (List.range' 15 5).all receiverOK = true := by
  decide +kernel
#print axioms checked_3
end RectangularH3.G29OneTarget
