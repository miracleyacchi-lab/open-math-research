import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows60To61 : ([60, 61] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows60To61
end RectangularH3.ThirdNegativeArithmetic
