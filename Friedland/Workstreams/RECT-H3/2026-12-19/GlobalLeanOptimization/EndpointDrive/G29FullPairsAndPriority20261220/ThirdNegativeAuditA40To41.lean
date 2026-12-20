import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows40To41 : ([40, 41] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows40To41
end RectangularH3.ThirdNegativeArithmetic
