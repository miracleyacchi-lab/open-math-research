import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows30To33 : ([30, 31, 32, 33] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows30To33
end RectangularH3.ThirdNegativeArithmetic
