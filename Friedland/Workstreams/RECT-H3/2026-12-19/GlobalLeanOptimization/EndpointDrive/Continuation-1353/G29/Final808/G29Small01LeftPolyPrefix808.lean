import G29Small01LeftPolyPrefix776
import G29Temporal01LActual808Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at776 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+776) =
      digit (2^32) G29Temporal32At776_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 776 comparisons
are imported, not evaluated again. -/
theorem packed_prefix808_physical (k : ℕ) (hk : k < 808) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h776 : k < 776
  · exact packed_prefix776_physical k h776
  · have hlen : k-776 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at776 ⟨k-776,hlen⟩)
    have he := next_thirty_two_actual_joined_at776.2 (k-776) hlen
    change (digit (2^40) packedmoments (k-776+776) : ZMod 1009) =
      (digit (2^32) G29Temporal32At776_01L.momentsPacked (k-776) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 776 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix808_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
