import BandWindow0PhysicalReadback
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
def c12Words1331 (j : Fin 34) : Nat := (#[90,579,121,738,588,43,411,207,889,583,811,620,463,1000,702,221,519,213,626,133,409,827,909,690,447,408,461,811,188,74,67,315,150,1] : Array Nat).getD j.val 0
end RectangularH3.LowDeficit.BAND
