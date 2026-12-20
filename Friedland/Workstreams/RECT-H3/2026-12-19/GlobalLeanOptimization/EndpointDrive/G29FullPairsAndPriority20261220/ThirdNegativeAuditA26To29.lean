import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows26To29 : ([26, 27, 28, 29] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows26To29
end RectangularH3.ThirdNegativeArithmetic
