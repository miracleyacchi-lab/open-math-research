import G29Small01LeftPolyPrefix456
import G29Temporal01LActual488Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at456 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+456) =
      digit (2^32) G29Temporal32At456_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 456 comparisons
are imported, not evaluated again. -/
theorem packed_prefix488_physical (k : ℕ) (hk : k < 488) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h456 : k < 456
  · exact packed_prefix456_physical k h456
  · have hlen : k-456 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at456 ⟨k-456,hlen⟩)
    have he := next_thirty_two_actual_joined_at456.2 (k-456) hlen
    change (digit (2^40) packedmoments (k-456+456) : ZMod 1009) =
      (digit (2^32) G29Temporal32At456_01L.momentsPacked (k-456) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 456 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix488_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
