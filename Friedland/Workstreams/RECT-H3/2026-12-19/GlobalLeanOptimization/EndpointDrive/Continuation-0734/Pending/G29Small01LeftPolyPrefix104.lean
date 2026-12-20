import G29Small01LeftPolyPrefix72
import G29Temporal01LActual104Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at72 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+72) =
      digit (2^32) G29Temporal32At72_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first seventy-two comparisons
are imported, not evaluated again. -/
theorem packed_prefix104_physical (k : ℕ) (hk : k < 104) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h72 : k < 72
  · exact packed_prefix72_physical k h72
  · have hlen : k-72 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at72 ⟨k-72,hlen⟩)
    have he := next_thirty_two_actual_joined_at72.2 (k-72) hlen
    change (digit (2^40) packedmoments (k-72+72) : ZMod 1009) =
      (digit (2^32) G29Temporal32At72_01L.momentsPacked (k-72) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 72 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix104_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
