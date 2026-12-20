import G29Block01OrdinaryPLUTerminal
import G29Block01OrdinaryBilinear

namespace RectangularH3.External.G29
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev ordinaryLeading01 (k : Fin 2) :=
  (ordinaryMatrix01 k).submatrix id Fin.castSucc

theorem flatBank_mulVec_eq_zero_of_rows {K Q J : Type*} [Field K] [Fintype Q]
    {m n : Nat} (A : Matrix (Fin 2 × Q) J K) (k : Fin 2) (sel : Fin m → J)
    (coord : Q ≃ Fin (n+1)) (q : Q → K)
    (hq : ∀ i, transposeRestricted01 A k (sel i) q = 0) :
    (flatBank01 A k sel coord).mulVec (q ∘ coord.symm) = 0 := by
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  change (∑ j : Fin (n+1), A (k,coord.symm j) (sel i) * q (coord.symm j)) = 0
  exact (coord.symm.sum_comp (fun z => A (k,z) (sel i) * q z)).trans (hq i)

theorem ordinaryCandidate_kernel_of_rows01 (k : Fin 2)
    (hq : ∀ i, transposeRestricted01 reducedMod01 k (ordinaryPick01 k i)
      (literalSharedQVec01 k) = 0) :
    (ordinaryMatrix01 k).mulVec (ordinaryCandidate01 k) = 0 :=
  flatBank_mulVec_eq_zero_of_rows reducedMod01 k (ordinaryPick01 k)
    ordinaryCoords01 (literalSharedQVec01 k) hq

theorem literal_bank_kernel_of_leading01 (k : Fin 2)
    (hP : Function.Injective (ordinaryLeading01 k).mulVec)
    (hq : (ordinaryMatrix01 k).mulVec (ordinaryCandidate01 k) = 0)
    (v : Fin 24 × Fin 46 → F01)
    (hv : ∀ i, transposeRestricted01 reducedMod01 k (ordinaryPick01 k i) v = 0) :
    ∃ t : F01, v = t • literalSharedQVec01 k := by
  apply transpose_bank_kernel_of_flat01 reducedMod01 k (ordinaryPick01 k)
    ordinaryCoords01 (literalSharedQVec01 k) _ v hv
  intro u hu
  exact ⟨u (Fin.last 1103), RectangularH3.g29_finSucc_kernel_line_of_leading_injective
    (ordinaryMatrix01 k) hP (ordinaryCandidate01 k) hq (ordinaryCandidate01_last k) u hu⟩

theorem block01_surj_from_leading_and_rows01
    (hP : ∀ k, Function.Injective (ordinaryLeading01 k).mulVec)
    (hq : ∀ k i, transposeRestricted01 reducedMod01 k (ordinaryPick01 k i)
      (literalSharedQVec01 k) = 0) :
    Function.Surjective
      (RectangularH3.Packet.wideBlock classify (0 : Fin 38) rows01 rawX01 rawY01).mulVec :=
  block01_surj_from_literal_bank_kernels
    (ordinaryPick01 0) (ordinaryPick01 1)
    (ordinaryPick01_kind 0) (ordinaryPick01_kind 1)
    (literal_bank_kernel_of_leading01 0 (hP 0) (ordinaryCandidate_kernel_of_rows01 0 (hq 0)))
    (literal_bank_kernel_of_leading01 1 (hP 1) (ordinaryCandidate_kernel_of_rows01 1 (hq 1)))

#print axioms ordinaryCandidate_kernel_of_rows01
#print axioms block01_surj_from_leading_and_rows01
end
end RectangularH3.External.G29
