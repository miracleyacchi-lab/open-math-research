import G29Small01LeftPolyPrefix424
import G29Temporal01LActual456Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at424 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+424) =
      digit (2^32) G29Temporal32At424_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 424 comparisons
are imported, not evaluated again. -/
theorem packed_prefix456_physical (k : ℕ) (hk : k < 456) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h424 : k < 424
  · exact packed_prefix424_physical k h424
  · have hlen : k-424 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at424 ⟨k-424,hlen⟩)
    have he := next_thirty_two_actual_joined_at424.2 (k-424) hlen
    change (digit (2^40) packedmoments (k-424+424) : ZMod 1009) =
      (digit (2^32) G29Temporal32At424_01L.momentsPacked (k-424) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 424 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix456_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
