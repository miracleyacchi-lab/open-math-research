import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows56To57 : ([56, 57] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows56To57
end RectangularH3.ThirdNegativeArithmetic
