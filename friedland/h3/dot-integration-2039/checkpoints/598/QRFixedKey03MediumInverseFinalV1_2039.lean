import QRFixedKey03MediumInverseProductV1_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey03
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
theorem medMRead:∀i j:Fin 42,(Mmed i j:K)=M i j:=by intro i;fin_cases i <;> decide +kernel
theorem medIRead:∀i j:Fin 42,(Imed i j:K)=Minv i j:=by intro i;fin_cases i <;> decide +kernel
theorem cinv:M*Minv=1:=by
  have hM : natZMatrix 1009 Mmed=M:=by ext i j; exact medMRead i j
  have hI : natZMatrix 1009 Imed=Minv:=by ext i j; exact medIRead i j
  rw [←hM,←hI]
  exact medInv
#print axioms cinv
end
end RectangularH3.FAOriginalQR2039.FixedKey03
