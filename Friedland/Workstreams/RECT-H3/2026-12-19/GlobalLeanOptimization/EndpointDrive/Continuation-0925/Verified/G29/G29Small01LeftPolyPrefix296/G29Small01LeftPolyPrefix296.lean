import G29Small01LeftPolyPrefix264
import G29Temporal01LActual296Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at264 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+264) =
      digit (2^32) G29Temporal32At264_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 264 comparisons
are imported, not evaluated again. -/
theorem packed_prefix296_physical (k : ℕ) (hk : k < 296) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h264 : k < 264
  · exact packed_prefix264_physical k h264
  · have hlen : k-264 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at264 ⟨k-264,hlen⟩)
    have he := next_thirty_two_actual_joined_at264.2 (k-264) hlen
    change (digit (2^40) packedmoments (k-264+264) : ZMod 1009) =
      (digit (2^32) G29Temporal32At264_01L.momentsPacked (k-264) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 264 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix296_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
