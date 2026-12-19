import G29Block01VerifiedSharedPivot
import G29Block01BankSelection
import G29OrdinaryBankReindex
import Mathlib.Logic.Equiv.Fin.Basic

namespace RectangularH3.External.G29
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Row-major order of the literal local transpose. -/
def ordinaryCoords01 : (Fin 24 × Fin 46) ≃ Fin (1103 + 1) := finProdFinEquiv

def ordinaryMatrix01 (k : Fin 2) : Matrix (Fin 1103) (Fin (1103+1)) F01 :=
  flatBank01 reducedMod01 k (ordinaryPick01 k) ordinaryCoords01

def ordinaryCandidate01 (k : Fin 2) (j : Fin (1103+1)) : F01 :=
  (literalSharedQVec01 k ∘ ordinaryCoords01.symm) j

theorem ordinaryCandidate01_last (k : Fin 2) : ordinaryCandidate01 k (Fin.last 1103) = 1 := by
  have h : ordinaryCoords01.symm (Fin.last 1103) = ((23 : Fin 24),(45 : Fin 46)) := by decide +kernel
  change literalSharedQVec01 k (ordinaryCoords01.symm (Fin.last 1103)) = 1
  rw [h]
  exact literalSharedQ01_last k

/-- Every hypothesis of the concrete PLU proof is explicit. The matrix on
    the left is the actual row-major restriction, not an external array. -/
structure OrdinaryPLU01 (k : Fin 2) where
  e : Equiv.Perm (Fin 1103)
  L : Matrix (Fin 1103) (Fin 1103) F01
  U : Matrix (Fin 1103) (Fin (1103+1)) F01
  factors : (ordinaryMatrix01 k).submatrix e id = L*U
  lower : L.IsLowerTriangular
  upper : (U.submatrix id Fin.castSucc).IsUpperTriangular
  lower_diag : ∀ i, L i i ≠ 0
  upper_diag : ∀ i, U i i.castSucc ≠ 0
  annihilates : U.mulVec (ordinaryCandidate01 k) = 0

end
end RectangularH3.External.G29
