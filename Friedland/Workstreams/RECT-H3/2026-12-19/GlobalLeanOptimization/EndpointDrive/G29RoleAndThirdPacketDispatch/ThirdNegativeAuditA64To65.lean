import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows64To65 : ([64, 65] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows64To65
end RectangularH3.ThirdNegativeArithmetic
