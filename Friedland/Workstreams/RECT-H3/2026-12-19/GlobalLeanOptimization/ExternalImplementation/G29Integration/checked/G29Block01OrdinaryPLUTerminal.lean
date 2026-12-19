import G29Block01OrdinaryCore
import G29RectPLUKernel

namespace RectangularH3.External.G29
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem literal_bank_kernel_of_plu01 (k : Fin 2) (P : OrdinaryPLU01 k)
    (v : Fin 24 × Fin 46 → F01)
    (hv : ∀ i, transposeRestricted01 reducedMod01 k (ordinaryPick01 k i) v = 0) :
    ∃ t : F01, v = t • literalSharedQVec01 k := by
  apply transpose_bank_kernel_of_flat01 reducedMod01 k (ordinaryPick01 k)
    ordinaryCoords01 (literalSharedQVec01 k) _ v hv
  intro u hu
  exact ⟨u (Fin.last 1103), RectangularH3.g29_finSucc_kernel_line_of_rect_plu
    P.e (ordinaryMatrix01 k) P.U P.L P.factors P.lower P.upper P.lower_diag P.upper_diag
    (ordinaryCandidate01 k) P.annihilates (ordinaryCandidate01_last k) u hu⟩

theorem block01_surj_from_two_literal_plu (P₀ : OrdinaryPLU01 0) (P₁ : OrdinaryPLU01 1) :
    Function.Surjective
      (RectangularH3.Packet.wideBlock classify (0 : Fin 38) rows01 rawX01 rawY01).mulVec :=
  block01_surj_from_literal_bank_kernels
    (ordinaryPick01 0) (ordinaryPick01 1)
    (ordinaryPick01_kind 0) (ordinaryPick01_kind 1)
    (literal_bank_kernel_of_plu01 0 P₀) (literal_bank_kernel_of_plu01 1 P₁)

#print axioms block01_surj_from_two_literal_plu
end
end RectangularH3.External.G29
