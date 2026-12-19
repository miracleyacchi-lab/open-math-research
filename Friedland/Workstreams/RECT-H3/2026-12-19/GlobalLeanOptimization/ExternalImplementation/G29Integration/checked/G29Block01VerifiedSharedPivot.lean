import G29Block01LiteralSharedValues
import G29Block01SharedPivot
import G29TwoBankReadback
import G29Block01FinalConditional

namespace RectangularH3.External.G29
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def literalSharedQVec01 (k : Fin 2) (q : Fin 24 × Fin 46) : F01 :=
  literalSharedQ01 k q.1 q.2

theorem literalRestrictedSharedValues01 (k : Fin 2) (b : Bool) :
    transposeRestricted01 reducedMod01 k (if b then 608 else 607) (literalSharedQVec01 k) =
      (if k.val = 0 then (if b then 188 else 407) else (if b then 9 else 603) : F01) := by
  change (∑ z : Fin 24 × Fin 46, reducedMod01 (k,z.1,z.2) (if b then 608 else 607) *
    literalSharedQ01 k z.1 z.2) = _
  rw [Fintype.sum_prod_type]
  exact literalSharedDot01_values k b

theorem literalSharedPivot01_nonzero :
    transposeRestricted01 reducedMod01 0 607 (literalSharedQVec01 0) *
        transposeRestricted01 reducedMod01 1 608 (literalSharedQVec01 1) -
      transposeRestricted01 reducedMod01 1 607 (literalSharedQVec01 1) *
        transposeRestricted01 reducedMod01 0 608 (literalSharedQVec01 0) ≠ 0 := by
  have h00 := literalRestrictedSharedValues01 0 false
  have h01 := literalRestrictedSharedValues01 0 true
  have h10 := literalRestrictedSharedValues01 1 false
  have h11 := literalRestrictedSharedValues01 1 true
  change transposeRestricted01 reducedMod01 0 607 (literalSharedQVec01 0) = 407 at h00
  change transposeRestricted01 reducedMod01 0 608 (literalSharedQVec01 0) = 188 at h01
  change transposeRestricted01 reducedMod01 1 607 (literalSharedQVec01 1) = 603 at h10
  change transposeRestricted01 reducedMod01 1 608 (literalSharedQVec01 1) = 9 at h11
  rw [h00, h11, h10, h01]
  exact sharedPivot01_nonzero

theorem block01_surj_from_literal_bank_kernels
    (sel₀ sel₁ : Fin 1103 → Fin 2208)
    (htag₀ : ∀ j, (selectedPoint01 (sel₀ j)).2.2 = [0])
    (htag₁ : ∀ j, (selectedPoint01 (sel₁ j)).2.2 = [1])
    (hker₀ : ∀ v, (∀ i, transposeRestricted01 reducedMod01 0 (sel₀ i) v = 0) →
      ∃ t : F01, v = t • literalSharedQVec01 0)
    (hker₁ : ∀ v, (∀ i, transposeRestricted01 reducedMod01 1 (sel₁ i) v = 0) →
      ∃ t : F01, v = t • literalSharedQVec01 1) :
    Function.Surjective
      (RectangularH3.Packet.wideBlock classify (0 : Fin 38) rows01 rawX01 rawY01).mulVec := by
  apply block01_surjective_of_checked_reduced
  apply two_bank_actual_transpose_surj reducedMod01 sel₀ sel₁ 607 608
    (literalSharedQVec01 0) (literalSharedQVec01 1) _ _ hker₀ hker₁ literalSharedPivot01_nonzero
  · rintro i ⟨p,q⟩
    exact reducedMod01_absent 1 p q _ (by rw [htag₀]; decide +kernel)
  · rintro i ⟨p,q⟩
    exact reducedMod01_absent 0 p q _ (by rw [htag₁]; decide +kernel)

#print axioms literalSharedPivot01_nonzero
#print axioms block01_surj_from_literal_bank_kernels
end
end RectangularH3.External.G29
