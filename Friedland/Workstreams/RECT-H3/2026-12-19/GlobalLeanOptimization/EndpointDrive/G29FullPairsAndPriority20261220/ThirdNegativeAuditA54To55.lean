import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows54To55 : ([54, 55] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows54To55
end RectangularH3.ThirdNegativeArithmetic
