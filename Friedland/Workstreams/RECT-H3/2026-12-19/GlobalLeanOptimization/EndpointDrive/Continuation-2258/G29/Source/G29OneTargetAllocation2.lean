import G29OneTargetAllocationData
namespace RectangularH3.G29OneTarget
set_option maxRecDepth 8000
theorem checked_2 :
    (List.range' 10 5).all donorOK = true ∧
    (List.range' 10 5).all receiverOK = true := by
  decide +kernel
#print axioms checked_2
end RectangularH3.G29OneTarget
