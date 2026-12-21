import G29Small01LeftPolyPrefix232
import G29Temporal01LActual264Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at232 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+232) =
      digit (2^32) G29Temporal32At232_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 232 comparisons
are imported, not evaluated again. -/
theorem packed_prefix264_physical (k : ℕ) (hk : k < 264) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h232 : k < 232
  · exact packed_prefix232_physical k h232
  · have hlen : k-232 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at232 ⟨k-232,hlen⟩)
    have he := next_thirty_two_actual_joined_at232.2 (k-232) hlen
    change (digit (2^40) packedmoments (k-232+232) : ZMod 1009) =
      (digit (2^32) G29Temporal32At232_01L.momentsPacked (k-232) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 232 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix264_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
