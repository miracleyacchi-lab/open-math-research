import G29Small01LeftPolyPrefix808
import G29Temporal01LActual840Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at808 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+808) =
      digit (2^32) G29Temporal32At808_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 808 comparisons
are imported, not evaluated again. -/
theorem packed_prefix840_physical (k : ℕ) (hk : k < 840) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h808 : k < 808
  · exact packed_prefix808_physical k h808
  · have hlen : k-808 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at808 ⟨k-808,hlen⟩)
    have he := next_thirty_two_actual_joined_at808.2 (k-808) hlen
    change (digit (2^40) packedmoments (k-808+808) : ZMod 1009) =
      (digit (2^32) G29Temporal32At808_01L.momentsPacked (k-808) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 808 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix840_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
