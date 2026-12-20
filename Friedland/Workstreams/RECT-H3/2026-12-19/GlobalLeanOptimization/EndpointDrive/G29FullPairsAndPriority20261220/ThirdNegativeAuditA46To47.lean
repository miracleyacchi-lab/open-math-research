import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows46To47 : ([46, 47] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows46To47
end RectangularH3.ThirdNegativeArithmetic
