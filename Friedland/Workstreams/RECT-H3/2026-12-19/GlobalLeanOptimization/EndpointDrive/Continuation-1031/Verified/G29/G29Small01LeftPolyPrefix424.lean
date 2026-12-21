import G29Small01LeftPolyPrefix392
import G29Temporal01LActual424Joined

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem same_digits_at392 :
    ∀ j : Fin 32, digit (2^40) packedmoments (j.val+392) =
      digit (2^32) G29Temporal32At392_01L.momentsPacked j.val := by decide +kernel

/-- Extend the existing physical Padé prefix. The first 392 comparisons
are imported, not evaluated again. -/
theorem packed_prefix424_physical (k : ℕ) (hk : k < 424) :
    (digit (2^40) packedmoments k : ZMod 1009) =
      moments exactScaled actualObserver actualInitial k := by
  by_cases h392 : k < 392
  · exact packed_prefix392_physical k h392
  · have hlen : k-392 < 32 := by omega
    have hd := congrArg (fun u : ℕ => (u : ZMod 1009))
      (same_digits_at392 ⟨k-392,hlen⟩)
    have he := next_thirty_two_actual_joined_at392.2 (k-392) hlen
    change (digit (2^40) packedmoments (k-392+392) : ZMod 1009) =
      (digit (2^32) G29Temporal32At392_01L.momentsPacked (k-392) : ZMod 1009) at hd
    rw [Nat.sub_add_cancel (by omega : 392 ≤ k)] at hd he
    exact hd.trans he
#print axioms packed_prefix424_physical
end
end RectangularH3.Krylov.Small01LeftPolyTapes
